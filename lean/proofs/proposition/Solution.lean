import Target
open Finset
abbrev Bit := ZMod 2
variable {E : Type} [DecidableEq E]

structure Blocks (E : Type) [DecidableEq E] where
  atPt : E → Finset E
  own : ∀ x, x ∈ atPt x
  eq : ∀ x y, x ∈ atPt y → atPt x = atPt y
  size : ∀ x, (atPt x).card = 3

instance : CoeFun (Blocks E) (fun _ => E → Finset E) := ⟨Blocks.atPt⟩

lemma Blocks.cls (R : Blocks E) (x y : E) : x ∈ R y ↔ R x = R y :=
  ⟨R.eq x y,fun h => h ▸ R.own x⟩

lemma Blocks.rev (R : Blocks E) {x y : E} (h : x ∈ R y) : y ∈ R x :=
  (R.cls _ _).mpr ((R.cls _ _).mp h).symm

lemma Blocks.three (R : Blocks E) (x : E) :
    ∃ a b : E, x ≠ a ∧ x ≠ b ∧ a ≠ b ∧ R x = {x,a,b} := by
  have h : ((R x).erase x).card = 2 := by rw [card_erase_of_mem (R.own x),R.size]
  obtain ⟨a,b,hne,he⟩ := card_eq_two.mp h
  have hn := notMem_erase x (R x)
  rw [he] at hn
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact ⟨a,b,hn.1,hn.2,hne,by rw [← he,insert_erase (R.own x)]⟩

lemma Blocks.third (R : Blocks E) {x y : E} (he : x ≠ y) (h : y ∈ R x) :
    ∃ z : E, x ≠ z ∧ y ≠ z ∧ R x = {x,y,z} := by
  obtain ⟨a,b,h1,h2,h3,h4⟩ := R.three x
  rw [h4,mem_insert,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · contradiction
  · exact ⟨b,h2,h3,h4⟩
  · exact ⟨a,h1,h3.symm,h4.trans (congrArg (insert x) (pair_comm _ _))⟩

def EvenB (R : Blocks E) (v : E → Bit) := ∀ x, ∑ i ∈ R x, v i = 0

-- Mark the slots in s, then add their block parities to all slots of each block.
-- On a self-dual code this sends any parity check to a codeword.
def deltaB (R : Blocks E) (s : Finset E) (i : E) : Bit :=
  (if i ∈ s then 1 else 0) + ∑ j ∈ s, if i ∈ R j then 1 else 0

def CompatibleB (R S : Blocks E) := ∀ x, EvenB S (deltaB R (S x))
def SimpleB (R S : Blocks E) := ∀ x y, y ∈ R x → y ∈ S x → x ≠ y → R x = S x

lemma triSum {M : Type} [AddCommMonoid M] (f : E → M) {x y z : E}
    (hx : x ≠ y) (hy : x ≠ z) (hz : y ≠ z) :
    (∑ i ∈ ({x,y,z} : Finset E), f i) = f x + (f y + f z) := by
  rw [sum_insert (by simp [hx,hy]),sum_insert (by simp [hz]),sum_singleton]

lemma twoBit (x : Bit) : x+x = 0 := by revert x; decide
lemma bitOne : (1:Bit) + 1 = 0 := by decide

lemma Blocks.diff (R S : Blocks E) (_hs : SimpleB R S)
    {x y : E} (h : R x ≠ S x) (hy : y ∈ R x) : R y ≠ S y := by
  intro e
  rw [R.eq y x hy] at e
  have hh := S.eq x y (e ▸ R.own x)
  exact h (e.trans hh.symm)

lemma simpleFlip {R S : Blocks E} (hs : SimpleB R S) : SimpleB S R :=
  fun x y h g e => (hs x y g h e).symm

lemma interOne {R S : Blocks E} (hs : SimpleB R S) {x y : E}
    (h : R x ≠ S x) (hr : y ∈ R x) (hne : x ≠ y) : y ∉ S x :=
  fun he => h (hs x y hr he hne)

lemma deltaValue {R S : Blocks E} (hs : SimpleB R S) {x : E}
    (h : R x ≠ S x) {i : E} (hi : i ∉ S x) :
    deltaB R (S x) i = if ∃ j ∈ S x, i ∈ R j then 1 else 0 := by
  rw [deltaB,ite_eq_right hi,zero_add]
  split
  next h' =>
    obtain ⟨j,hj,hij⟩ := h'
    rw [sum_eq_single_of_mem j hj,ite_eq_left hij]
    intro k hk hkj
    apply ite_eq_right
    intro hik
    have h1 := S.diff R (simpleFlip hs) (Ne.symm h) hk
    have h2 : R j = R k := (R.eq i j hij).symm.trans (R.eq i k hik)
    exact h1 (simpleFlip hs k j (by rw [S.eq _ _ hk]; exact hj)
      ((R.cls _ _).mpr h2) hkj)
  next h' =>
    exact sum_eq_zero fun j hj => ite_eq_right (fun hi' => h' ⟨j,hj,hi'⟩)
def MeetsB (R S : Blocks E) (x y : E) := ∃ i ∈ R x, S i = S y

variable {R S : Blocks E}

lemma crossBit (R S : Blocks E) (hs : SimpleB R S) (hc : CompatibleB S R)
    {x y a b : E} (hx : R x ≠ S x) (hxy : S x = S y) (hne : R x ≠ R y)
    (ha : x ≠ a) (hb : x ≠ b) (hab : a ≠ b) (hr : R x = {x,a,b}) :
    MeetsB R S y a ↔ ¬ MeetsB R S y b := by
  classical
  have hy : S y ≠ R y := S.diff R (simpleFlip hs) hx.symm ((S.cls _ _).mpr hxy.symm)
  have h (i : E) (hi : i ∈ R x) : deltaB S (R y) i = if MeetsB R S y i then 1 else 0 := by
    have ho : i ∉ R y := fun e => hne ((R.eq i x hi).symm.trans (R.eq i y e))
    rw [deltaValue (simpleFlip hs) hy ho]
    simp only [S.cls,MeetsB,eq_comm (a := S i)]
    split <;> simp_all only [↓reduceIte]
  have e := hc y x
  rw [hr,triSum _ ha hb hab,h x (R.own x),h a (by simp [hr]),h b (by simp [hr]),
    ite_eq_left (show MeetsB R S y x from ⟨y,R.own y,hxy.symm⟩)] at e
  by_cases h1 : MeetsB R S y a <;> by_cases h2 : MeetsB R S y b <;> simp [h1,h2,bitOne] at e ⊢

lemma squareB (hs : SimpleB R S) (hc : CompatibleB S R)
    {x y : E} (hx : R x ≠ S x) (hxy : S x = S y) (hne : R x ≠ R y) :
    ∃ a b, R a = R x ∧ R b = R y ∧ S a = S b ∧ S a ≠ S x := by
  obtain ⟨i,j,h1,h2,h3,h4⟩ := R.three x
  have hk (z : E) (hz : x ≠ z) (hr : z ∈ R x) (hm : MeetsB R S y z) :
      ∃ a b, R a = R x ∧ R b = R y ∧ S a = S b ∧ S a ≠ S x := by
    obtain ⟨b,hb,he⟩ := hm
    exact ⟨z,b,R.eq _ _ hr,R.eq _ _ hb,he.symm,fun e =>
      interOne hs hx hr hz ((S.cls _ _).mpr e)⟩
  have h := crossBit R S hs hc hx hxy hne h1 h2 h3 h4
  by_cases hi : MeetsB R S y j
  · exact hk j h2 (by simp [h4]) hi
  exact hk i h1 (by simp [h4]) (h.mpr hi)

lemma distinctB (hs : SimpleB R S) {x y : E} (hx : R x ≠ S x)
    (h : R x = R y) (e : x ≠ y) : S x ≠ S y :=
  fun he => hx (hs x y ((R.cls _ _).mpr h.symm) ((S.cls _ _).mpr he.symm) e)

lemma absentB (hs : SimpleB R S) (hc : CompatibleB S R)
    {x y a b : E} (hx : R x ≠ S x) (hxy : S x = S y) (hne : R x ≠ R y)
    (hra : R a = R x) (ha : S a ≠ S x) (hma : MeetsB R S y a)
    (hrb : R b = R x) (hb : S b ≠ S x) (hab : S b ≠ S a) :
    ¬ MeetsB R S y b := by
  have h1 : x ≠ a := fun e => ha (congrArg S e.symm)
  have h2 : x ≠ b := fun e => hb (congrArg S e.symm)
  have h3 : a ≠ b := fun e => hab (congrArg S e.symm)
  have h4 : R x = {x,a,b} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
      exact ⟨R.own x,(R.cls _ _).mpr hra,(R.cls _ _).mpr hrb⟩
    simp [R.size,h1,h2,h3]
  exact (crossBit R S hs hc hx hxy hne h1 h2 h3 h4).mp hma

lemma threeRows {x y z : E} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : S x = {x,y,z}) (i : E) (hi : S i = S x) :
    R i = R x ∨ R i = R y ∨ R i = R z := by
  have e := (S.cls i x).mpr hi
  simp only [h,mem_insert,mem_singleton] at e
  rcases e with rfl|rfl|rfl <;> simp

lemma colTriple {x y z : E} (h : S x = S y) (g : S x = S z)
    (ha : R x ≠ R y) (hb : R x ≠ R z) (hc : R y ≠ R z) :
    S x = {x,y,z} := by
  have h1 : x ≠ y := fun e => ha (congrArg R e)
  have h2 : x ≠ z := fun e => hb (congrArg R e)
  have h3 : y ≠ z := fun e => hc (congrArg R e)
  symm
  apply eq_of_subset_of_card_le
  · rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨S.own x,(S.cls _ _).mpr h.symm,(S.cls _ _).mpr g.symm⟩
  simp [S.size,h1,h2,h3]

lemma thirdRow (hs : SimpleB R S) (hc : CompatibleB R S)
    {x y z a b : E} (hx : S x ≠ R x)
    (hxy : S x = S y) (hxz : S x = S z)
    (rxy : R x ≠ R y) (rxz : R x ≠ R z) (ryz : R y ≠ R z)
    (ha : R a = R x) (hb : R b = R y) (hsab : S a = S b) (hh : S a ≠ S x) :
    (¬ MeetsB S R a z) ∧ ∃ i, S i = S a ∧ R i ≠ R x ∧ R i ≠ R y ∧ R i ≠ R z := by
  have ha' := R.diff S hs hx.symm ((R.cls _ _).mpr ha)
  have hz : ¬ MeetsB S R a z := absentB (simpleFlip hs) hc hx ha.symm hh.symm
    hxy.symm (Ne.symm rxy) ⟨b,(S.cls _ _).mpr hsab.symm,hb⟩ hxz.symm rxz.symm ryz.symm
  have hab : R a ≠ R b := by rw [ha,hb]; exact rxy
  obtain ⟨i,hi,hj,he⟩ := S.third (show a ≠ b from fun e => hab (congrArg R e))
    ((S.cls _ _).mpr hsab.symm)
  have his : S i = S a := (S.cls _ _).mp (by simp [he])
  have hbi := S.diff R (simpleFlip hs) ha'.symm ((S.cls _ _).mpr hsab.symm)
  refine ⟨hz,i,his,?_,?_,fun e => hz ⟨i,(S.cls _ _).mpr his,e⟩⟩
  · rw [← ha]
    exact Ne.symm (distinctB (simpleFlip hs) ha'.symm his.symm hi)
  · rw [← hb]
    exact Ne.symm (distinctB (simpleFlip hs) hbi (hsab.symm.trans his.symm) hj)

lemma rowMatch (hs : SimpleB R S) (hc : CompatibleB R S)
    {a b i c d j : E} (hb : R b ≠ S b)
    (sab : S a = S b) (sai : S a = S i)
    (scd : S c = S d) (scj : S c = S j) (sac : S a ≠ S c)
    (rbc : R b = R c) (rab : R a ≠ R b) (rai : R a ≠ R i) (rbi : R b ≠ R i)
    (rcd : R c ≠ R d) (rcj : R c ≠ R j) (rdj : R d ≠ R j)
    (rad : R a ≠ R d) (raj : R a ≠ R j) (rid : R i ≠ R d) : R i = R j := by
  obtain ⟨k,l,hk,hl,hkl,hne⟩ := squareB (simpleFlip hs) hc hb.symm rbc
    (by rw [← sab]; exact sac)
  have he : R k = R a ∨ R k = R b ∨ R k = R i :=
    threeRows (R := R) (fun e => rab (congrArg R e)) (fun e => rai (congrArg R e))
      (fun e => rbi (congrArg R e)) (colTriple sab sai rab rai rbi) k (hk.trans sab.symm)
  have hf : R l = R c ∨ R l = R d ∨ R l = R j :=
    threeRows (R := R) (fun e => rcd (congrArg R e)) (fun e => rcj (congrArg R e))
      (fun e => rdj (congrArg R e)) (colTriple scd scj rcd rcj rdj) l hl
  grind only

lemma fourInj {α : Type} {x y z w : α} (e1 : x ≠ y) (e2 : x ≠ z) (e3 : x ≠ w)
    (e4 : y ≠ z) (e5 : y ≠ w) (e6 : z ≠ w) : Function.Injective ![x,y,z,w] := by
  intro j k
  fin_cases j <;> fin_cases k <;> simp [e1,e2,e3,e4,e5,e6,e1.symm,e2.symm,e3.symm,e4.symm,e5.symm,e6.symm]

abbrev Four := Fin 4
def CubeB (R S : Blocks E) (r c : Four → Finset E) :=
  Function.Injective r ∧ Function.Injective c ∧
    ∀ i j : Four, i ≠ j → ∃ x, R x = r i ∧ S x = c j

-- Once double intersections have been handled, a disagreement forces
-- four rows and four columns meeting at all twelve off-diagonal positions.
lemma cubeB (hs : SimpleB R S) (hc : CompatibleB R S) (hd : CompatibleB S R)
    {x : E} (hx : R x ≠ S x) : ∃ r c, CubeB R S r c := by
  obtain ⟨y,z,xy,xz,yz,h⟩ := S.three x
  have sy : S x = S y := ((S.cls y x).mp (by simp [h])).symm
  have sz : S x = S z := ((S.cls z x).mp (by simp [h])).symm
  have hy := S.diff R (simpleFlip hs) hx.symm ((S.cls _ _).mpr sy.symm)
  have hz := S.diff R (simpleFlip hs) hx.symm ((S.cls _ _).mpr sz.symm)
  have p := distinctB (simpleFlip hs) hx.symm sy xy
  have q := distinctB (simpleFlip hs) hx.symm sz xz
  have t := distinctB (simpleFlip hs) hy (sy.symm.trans sz) yz
  obtain ⟨a,b,ra,rb,sab,sa⟩ := squareB hs hd hx sy p
  obtain ⟨c,d,rc,rd,scd,sc⟩ := squareB hs hd hy.symm (sy.symm.trans sz) t
  obtain ⟨e,f,re,rf,sef,se⟩ := squareB hs hd hz.symm sz.symm q.symm
  obtain ⟨hza,i,si,ix,iy,iz⟩ := thirdRow hs hc hx.symm sy sz p q t ra rb sab sa
  obtain ⟨hxc,j,sj,jy,jz,jx⟩ := thirdRow hs hc hy (sy.symm.trans sz) sy.symm t p.symm q.symm rc rd scd sc
  obtain ⟨hye,k,sk,kz,kx,ky⟩ := thirdRow hs hc hz sz.symm (sz.symm.trans sy) q.symm t.symm p re rf sef se
  have ac : S a ≠ S c := fun u => hxc ⟨a,(S.cls _ _).mpr u,ra⟩
  have ae : S a ≠ S e := fun u => hza ⟨e,(S.cls _ _).mpr u.symm,re⟩
  have ce : S c ≠ S e := fun u => hye ⟨c,(S.cls _ _).mpr u,rc⟩
  have hb := R.diff S hs hy.symm ((R.cls _ _).mpr rb)
  have hD := R.diff S hs hz.symm ((R.cls _ _).mpr rd)
  have ij := rowMatch hs hc hb sab si.symm scd sj.symm ac (rb.trans rc.symm)
    (by rw [ra,rb]; exact p) (by rw [ra]; exact ix.symm) (by rw [rb]; exact iy.symm)
    (by rw [rc,rd]; exact t) (by rw [rc]; exact jy.symm) (by rw [rd]; exact jz.symm)
    (by rw [ra,rd]; exact q) (by rw [ra]; exact jx.symm) (by rw [rd]; exact iz)
  have jk := rowMatch hs hc hD scd sj.symm sef sk.symm ce (rd.trans re.symm)
    (by rw [rc,rd]; exact t) (by rw [rc]; exact jy.symm) (by rw [rd]; exact jz.symm)
    (by rw [re,rf]; exact q.symm) (by rw [re]; exact kz.symm) (by rw [rf]; exact kx.symm)
    (by rw [rc,rf]; exact p.symm) (by rw [rc]; exact ky.symm) (by rw [rf]; exact jx)
  refine ⟨![R x,R y,R z,R i],![S c,S e,S a,S x],fourInj p q ix.symm t iy.symm iz.symm,
    fourInj ce ac.symm (by rw [sy]; exact sc) ae.symm (by rw [sz]; exact se) sa,?_⟩
  intro u v huv
  fin_cases u <;> fin_cases v <;> try exact False.elim (huv rfl)
  · exact ⟨f,rf,sef.symm⟩
  · exact ⟨a,ra,rfl⟩
  · exact ⟨x,rfl,rfl⟩
  · exact ⟨c,rc,rfl⟩
  · exact ⟨b,rb,sab.symm⟩
  · exact ⟨y,rfl,sy.symm⟩
  · exact ⟨d,rd,scd.symm⟩
  · exact ⟨e,re,rfl⟩
  · exact ⟨z,rfl,sz.symm⟩
  · exact ⟨j,ij.symm,sj⟩
  · exact ⟨k,(ij.trans jk).symm,sk⟩
  · exact ⟨i,rfl,si⟩

structure Ports (R S : Blocks E) where
  r : Four → Finset E
  c : Four → Finset E
  ri : Function.Injective r
  ci : Function.Injective c
  f : Four → Four → E
  row : ∀ i j, i ≠ j → R (f i j) = r i
  col : ∀ i j, i ≠ j → S (f i j) = c j

lemma portsExist {r c} (h : CubeB R S r c) : Nonempty (Ports R S) := by
  obtain ⟨hi,hj,h⟩ := h
  obtain ⟨w,_⟩ := h 0 1 (by decide)
  have h' (i j : Four) : ∃ x, i ≠ j → R x = r i ∧ S x = c j := by
    by_cases e : i = j
    · exact ⟨w,fun he => False.elim (he e)⟩
    obtain ⟨x,hx⟩ := h i j e
    exact ⟨x,fun _ => hx⟩
  choose f hf using h'
  exact ⟨⟨r,c,hi,hj,f,fun i j h => (hf i j h).1,fun i j h => (hf i j h).2⟩⟩

def Ports.tr (p : Ports R S) : Ports S R :=
  ⟨p.c,p.r,p.ci,p.ri,fun i j => p.f j i,fun _ _ h => p.col _ _ h.symm,
    fun _ _ h => p.row _ _ h.symm⟩

variable (p : Ports R S)
lemma Ports.cell {i j k l} (h : i ≠ j) (g : k ≠ l) (e : p.f i j = p.f k l) :
    i = k ∧ j = l :=
  ⟨p.ri (by rw [← p.row _ _ h,← p.row _ _ g,e]), p.ci (by rw [← p.col _ _ h,← p.col _ _ g,e])⟩

lemma Ports.memRow {x i} : x ∈ p.r i ↔ R x = p.r i := by
  obtain ⟨j,h⟩ : ∃ j : Four, i ≠ j := exists_ne i |>.imp fun _ e => e.symm
  rw [← p.row i j h,R.cls]

lemma Ports.inj (i : Four) : Set.InjOn (p.f i) (↑(univ.erase i) : Set Four) := by
  intro j hj k hk e
  exact (p.cell (ne_of_mem_erase hj).symm (ne_of_mem_erase hk).symm e).2

lemma Ports.cover (i : Four) : (univ.erase i).image (p.f i) = p.r i := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (p.memRow).mpr (p.row _ _ (ne_of_mem_erase hj).symm)
  obtain ⟨j,h⟩ : ∃ j : Four, i ≠ j := exists_ne i |>.imp fun _ e => e.symm
  rw [card_image_of_injOn (p.inj i),← p.row _ _ h,R.size,card_erase_of_mem (mem_univ i)]
  decide

lemma Ports.port {x i} (h : R x = p.r i) : ∃ j, i ≠ j ∧ p.f i j = x := by
  have he := p.memRow.mpr h
  rw [← p.cover] at he
  obtain ⟨j,hj,hx⟩ := mem_image.mp he
  exact ⟨j,(ne_of_mem_erase hj).symm,hx⟩

def Ports.inside (x : E) := ∃ i, R x = p.r i

open Classical in
noncomputable def Ports.turn (x : E) : E :=
  if h : p.inside x then
    p.f (p.port h.choose_spec).choose h.choose
  else x

lemma Ports.turnCell {i j} (h : i ≠ j) : p.turn (p.f i j) = p.f j i := by
  have ha : p.inside (p.f i j) := ⟨i,p.row _ _ h⟩
  rw [Ports.turn,dite_eq_left ha]
  obtain ⟨h1,h2⟩ := p.cell (p.port ha.choose_spec).choose_spec.1 h
    (p.port ha.choose_spec).choose_spec.2
  exact congrArg₂ p.f h2 h1

lemma Ports.outside {x} (h : ¬ p.inside x) : p.turn x = x := by
  rw [Ports.turn,dite_eq_right h]

noncomputable def Ports.perm : Equiv.Perm E := by
  have he : Function.Involutive p.turn := by
    intro x
    by_cases h : p.inside x
    · obtain ⟨i,hi⟩ := h
      obtain ⟨j,hj,rfl⟩ := p.port hi
      rw [p.turnCell hj,p.turnCell hj.symm]
    rw [p.outside h,p.outside h]
  exact ⟨p.turn,p.turn,he,he⟩

lemma Ports.align (x : E) (hx : p.inside x) (y : E) :
    R y = R x ↔ S (p.turn y) = S (p.turn x) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj,rfl⟩ := p.port hi
  rw [p.turnCell hj,p.col _ _ hj.symm,hi]
  constructor
  · intro e
    obtain ⟨k,hk,rfl⟩ := p.port e
    rw [p.turnCell hk,p.col _ _ hk.symm]
  intro e
  obtain ⟨k,hk,g⟩ := p.tr.port (i := i) e
  change p.f k i = p.turn y at g
  have hy : p.f i k = y := by
    apply p.perm.injective
    exact (p.turnCell hk).trans g
  rw [← hy,p.row _ _ hk]

lemma Ports.diff (x : E) (hx : p.inside x) : R x ≠ S x := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj,rfl⟩ := p.port hi
  obtain ⟨k,hk⟩ := (show ∀ i j : Four, ∃ k : Four, k ≠ i ∧ k ≠ j by decide) i j
  intro e
  have hy : p.f i k ∈ R (p.f i j) := (R.cls _ _).mpr ((p.row _ _ hk.1.symm).trans hi.symm)
  rw [e,S.cls,p.col _ _ hk.1.symm,p.col _ _ hj] at hy
  exact hk.2 (p.ci hy)

lemma Ports.colSize (i : Four) : (p.c i).card = 3 := by
  obtain ⟨j,h⟩ := exists_ne i
  rw [← p.col _ _ h,S.size]

lemma Ports.bitCell {i j} (h : i ≠ j) (l : Four) :
    deltaB R (p.c l) (p.f i j) = if i = l ∨ j = l then 0 else 1 := by
  have he : p.f i j ∈ p.c l ↔ j = l := by
    rw [show p.c l = p.tr.r l from rfl,p.tr.memRow,p.col _ _ h]
    exact p.ci.eq_iff
  have ht : (∑ k ∈ p.c l, if p.f i j ∈ R k then (1:Bit) else 0) =
      if i = l then 0 else 1 := by
    change (∑ k ∈ p.tr.r l, if p.f i j ∈ R k then (1:Bit) else 0) = _
    rw [← p.tr.cover,sum_image (p.tr.inj l)]
    have hk : ∀ k ∈ univ.erase l, (if p.f i j ∈ R (p.tr.f l k) then (1:Bit) else 0) =
        if k = i then 1 else 0 := by
      intro k g
      change (if p.f i j ∈ R (p.f k l) then (1:Bit) else 0) = _
      simp only [p.memRow,p.row _ _ h,p.row _ _ (ne_of_mem_erase g),p.ri.eq_iff,eq_comm (a := i)]
    rw [sum_congr rfl hk,sum_ite_eq']
    simp
  simp only [deltaB,ht,he]
  by_cases a : i = l
  · simp [a,show j ≠ l by exact fun e => h (a.trans e.symm)]
  by_cases b : j = l <;> simp [a,b,bitOne]

lemma Ports.bitOut {x} (hx : ¬p.inside x) (l : Four) : deltaB R (p.c l) x = 0 := by
  have he (k) (hk : k ∈ p.c l) : x ∉ R k := by
    obtain ⟨i,h,g⟩ := p.tr.port (i := l) (p.tr.memRow.mp hk)
    exact fun h' => hx ⟨i,(R.eq _ _ h').trans (by rw [← g]; exact p.row _ _ h.symm)⟩
  have ho : x ∉ p.c l := fun h => he x h (R.own x)
  rw [deltaB,ite_eq_right ho,zero_add]
  exact sum_eq_zero fun k hk => ite_eq_right (he _ hk)

def Ports.val (v : E → Bit) (i j : Four) := if j = i then 0 else v (p.f i j)

lemma Ports.parity (v : E → Bit) (h : EvenB R v) (i : Four) :
    ∑ j, p.val v i j = 0 := by
  obtain ⟨k,hk⟩ := exists_ne i
  have e := h (p.f i k)
  rw [p.row _ _ hk.symm,← p.cover,sum_image (p.inj i)] at e
  rw [← add_sum_erase _ _ (mem_univ i)]
  simp only [Ports.val,↓reduceIte,zero_add]
  exact (sum_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj)).trans e

lemma sumFlip (v : E → Bit) (hr : EvenB R v) (hs : EvenB S v) (i : Four) :
    ∑ j, (p.val v i j + p.val v j i) = 0 := by
  rw [sum_add_distrib,p.parity v hr,zero_add]
  have h := p.tr.parity v hs i
  simpa only [Ports.val,Ports.tr,eq_comm (a := i)] using h

def bothV (v : E → Bit) (i j : Four) := v (p.f i j) + v (p.f j i)
def repairBit (a b c : Bit) (i j : Four) : Bit :=
  (a * (if i = 1 ∨ j = 1 then 0 else 1) +
   b * (if i = 2 ∨ j = 2 then 0 else 1)) +
   c * (if i = 3 ∨ j = 3 then 0 else 1)

lemma threeZero (x y z : Bit) (e : x + (y + z) = 0) : x = y + z := by
  apply add_right_cancel (b := y+z)
  exact e.trans (twoBit _).symm

lemma repairEq (v : E → Bit) (hr : EvenB R v) (hs : EvenB S v) (i j : Four) (h : i ≠ j) :
    bothV p v i j =
    repairBit (bothV p v 2 3) (bothV p v 1 3) (bothV p v 1 2) i j := by
  have hh (k : Four) : (∑ l, bothV p v k l) = 0 := by
    refine Eq.trans (sum_congr rfl ?_) (sumFlip p v hr hs k)
    intro l _
    by_cases he : k = l
    · subst k; simp [bothV,Ports.val,twoBit]
    simp [bothV,Ports.val,he,Ne.symm he]
  have h1 := hh 1
  have h2 := hh 2
  have h3 := hh 3
  have hd (k : Four) : bothV p v k k = 0 := twoBit _
  have hc (k l : Four) : bothV p v k l = bothV p v l k := add_comm _ _
  have h4 (k : Four) : (∑ l, bothV p v k l) = bothV p v k 0 +
      (bothV p v k 1 + (bothV p v k 2 + bothV p v k 3)) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  simp only [h4,hd,zero_add,add_zero] at h1 h2 h3
  change bothV p v 1 0 + (bothV p v 1 2 + bothV p v 1 3) = 0 at h1
  change bothV p v 2 0 + (bothV p v 2 1 + bothV p v 2 3) = 0 at h2
  change bothV p v 3 0 + (bothV p v 3 1 + bothV p v 3 2) = 0 at h3
  have ha := threeZero _ _ _ h1
  have hb := threeZero _ _ _ h2
  have hg := threeZero _ _ _ h3
  fin_cases i <;> fin_cases j <;> first | exact False.elim (h rfl) |
    simp [repairBit,hc 0 1,hc 0 2,hc 0 3,ha,hb,hg,hc 2 1,hc 3 1,hc 3 2,add_comm]

-- The difference between an even matrix and its transpose is a sum
-- of three triangle patterns. Each is the projection of a column check.
lemma preservesTurn (L : AddSubgroup (E → Bit)) (he : ∀ v ∈ L, EvenB R v ∧ EvenB S v)
    (hd : ∀ i, deltaB R (p.c i) ∈ L) (v : E → Bit) (hv : v ∈ L) :
    (fun x => v (p.turn x)) ∈ L := by
  have hm (a : Bit) (i) : a • deltaB R (p.c i) ∈ L := by
    rcases (show ∀ a : Bit, a = 0 ∨ a = 1 by decide) a with rfl|rfl
    · rw [zero_smul]; exact L.zero_mem
    · rw [one_smul]; exact hd i
  have h := L.add_mem hv (L.add_mem (L.add_mem (hm (bothV p v 2 3) 1)
    (hm (bothV p v 1 3) 2)) (hm (bothV p v 1 2) 3))
  refine Eq.mp (congrArg (· ∈ L) ?_) h
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hx : p.inside x
  · obtain ⟨i,g⟩ := hx
    obtain ⟨j,hj,rfl⟩ := p.port g
    rw [p.turnCell hj,p.bitCell hj,p.bitCell hj,p.bitCell hj]
    change v (p.f i j) + repairBit _ _ _ i j = _
    rw [← repairEq p v (he v hv).1 (he v hv).2 i j hj]
    rw [bothV,← add_assoc,twoBit,zero_add]
  simp [p.outside hx,p.bitOut hx]

def ClosedB (R : Blocks E) (L : AddSubgroup (E → Bit)) :=
  (∀ v ∈ L, EvenB R v) ∧
  ∀ s : Finset E, (∀ v ∈ L, (∑ i ∈ s, v i) = 0) → deltaB R s ∈ L

def GainB (R S : Blocks E) (L : AddSubgroup (E → Bit)) :=
  ∃ u : Equiv.Perm E, Function.Involutive u ∧ (∀ v ∈ L, v ∘ u ∈ L) ∧
    (∀ x, R x = S x → u x = x) ∧
    ∃ x, R x ≠ S x ∧ ∀ y, R y = R x ↔ S (u y) = S (u x)

lemma gainDouble (L : AddSubgroup (E → Bit)) (hr : ClosedB R L) (hs : ClosedB S L)
    (h : ¬ SimpleB R S) : GainB R S L := by
  unfold SimpleB at h
  push Not at h
  obtain ⟨x,y,hR,hS,hxy,hne⟩ := h
  obtain ⟨a,hxa,hya,ra⟩ := R.third hxy hR
  obtain ⟨b,hxb,hyb,sb⟩ := S.third hxy hS
  have hab : a ≠ b := fun e => hne (by rw [ra,sb,e])
  have he (v) (hv : v ∈ L) : v a = v b := by
    have e := hr.1 v hv x
    have f := hs.1 v hv x
    rw [ra,triSum _ hxy hxa hya] at e
    rw [sb,triSum _ hxy hxb hyb] at f
    exact add_left_cancel (add_left_cancel (e.trans f.symm))
  refine ⟨Equiv.swap a b,fun i => (Equiv.swap a b).left_inv i,?_,?_,x,hne,?_⟩
  · intro v hv
    have ee : v ∘ Equiv.swap a b = v := by
      funext i
      by_cases hi : i = a
      · simp [hi,he v hv]
      by_cases hj : i = b
      · simp [hj,he v hv]
      simp [Equiv.swap_apply_of_ne_of_ne hi hj]
    rwa [ee]
  · intro i hi
    apply Equiv.swap_apply_of_ne_of_ne
    · rintro rfl
      have ha := R.eq i x (by simp [ra])
      have hx : x ∈ S i := by rw [← hi,ha]; exact R.own x
      exact hne (ha.symm.trans (hi.trans (S.eq _ _ hx).symm))
    · rintro rfl
      have hb := S.eq i x (by simp [sb])
      have hx : x ∈ R i := by rw [hi,hb]; exact S.own x
      exact hne ((R.eq _ _ hx).trans (hi.trans hb))
  intro k
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,← R.cls,← S.cls,ra,sb]
  by_cases e : k = a
  · simp [e]
  by_cases f : k = b
  · simp [f,hxb.symm,hyb.symm,hxa.symm,hya.symm,hab.symm,hab]
  simp [Equiv.swap_apply_of_ne_of_ne e f,e,f]

lemma gainSimple (L : AddSubgroup (E → Bit)) (hr : ClosedB R L) (hs : ClosedB S L)
    (hsim : SimpleB R S) (x : E) (h : R x ≠ S x) : GainB R S L := by
  have h1 : CompatibleB R S := fun i => hs.1 _ (hr.2 _ (fun _ hv => hs.1 _ hv i))
  have h2 : CompatibleB S R := fun i => hr.1 _ (hs.2 _ (fun _ hv => hr.1 _ hv i))
  obtain ⟨r,c,hc⟩ := cubeB hsim h1 h2 h
  obtain ⟨p⟩ := portsExist hc
  have hd (i) : deltaB R (p.c i) ∈ L := by
    obtain ⟨j,hj⟩ := exists_ne i
    rw [← p.col j i hj]
    exact hr.2 _ (fun _ hv => hs.1 _ hv _)
  have hi : p.inside (p.f 0 1) := ⟨0,p.row 0 1 (by decide)⟩
  exact ⟨p.perm,fun a => p.perm.left_inv a,
    preservesTurn p L (fun _ hv => ⟨hr.1 _ hv,hs.1 _ hv⟩) hd,
    fun a ha => p.outside fun h => p.diff a h ha,
    _,p.diff _ hi,p.align _ hi⟩

def pullB (S : Blocks E) (u : Equiv.Perm E) : Blocks E where
  atPt x := (S (u x)).image u.symm
  own x := mem_image.mpr ⟨u x,S.own _,u.symm_apply_apply _⟩
  eq x y h := by
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    rw [← he,u.apply_symm_apply,S.eq _ _ hz]
  size x := (card_image_of_injective _ u.symm.injective).trans (S.size _)

lemma pullCls (S : Blocks E) (u : Equiv.Perm E) (x y : E) :
    pullB S u x = pullB S u y ↔ S (u x) = S (u y) := by
  rw [← (pullB S u).cls,← S.cls]
  change x ∈ (S (u y)).image u.symm ↔ _
  simp [Equiv.symm_apply_eq]

lemma blockIff (R S : Blocks E) (x : E) :
    R x = S x ↔ ∀ y, R y = R x ↔ S y = S x := by
  simp only [← R.cls,← S.cls]
  exact Finset.ext_iff

def CarriesB (u : Equiv.Perm E) (L K : AddSubgroup (E → Bit)) :=
  (∀ v ∈ K, v ∘ u ∈ L) ∧ ∀ w ∈ L, ∃ v ∈ K, v ∘ u = w

lemma closedPull (S : Blocks E) (u : Equiv.Perm E) {L K : AddSubgroup (E → Bit)}
    (hs : ClosedB S K) (hu : CarriesB u L K) : ClosedB (pullB S u) L := by
  constructor
  · intro w hw x
    obtain ⟨v,hv,rfl⟩ := hu.2 _ hw
    change (∑ i ∈ (S (u x)).image u.symm, v (u i)) = 0
    rw [sum_image (u.symm.injective.injOn)]
    simp only [u.apply_symm_apply]
    exact hs.1 v hv _
  intro s he
  have hd := hs.2 (s.image u) (by
    intro v hv
    rw [sum_image u.injective.injOn]
    exact he _ (hu.1 _ hv))
  have e : deltaB (pullB S u) s = deltaB S (s.image u) ∘ u := by
    funext i
    simp [deltaB,pullB,mem_image,Equiv.symm_apply_eq,sum_image u.injective.injOn]
  rw [e]
  exact hu.1 _ hd

variable [Fintype E]
-- Maximize the number of aligned slots among all permutations carrying
-- one expanded code onto the other. Either repair strictly increases it.
theorem optimizeB (R S : Blocks E) {L K : AddSubgroup (E → Bit)}
    (hr : ClosedB R L) (hs : ClosedB S K) (h : ∃ u, CarriesB u L K) :
    ∃ u, CarriesB u L K ∧ ∀ x y, R y = R x ↔ S (u y) = S (u x) := by
  classical
  let pool := univ.filter (fun u : Equiv.Perm E => CarriesB u L K)
  let score := fun u : Equiv.Perm E => univ.filter (fun i => R i = pullB S u i)
  obtain ⟨v,hv⟩ := h
  obtain ⟨u,hu,hm⟩ := exists_max_image pool (fun u => (score u).card)
    ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have he := (mem_filter.mp hu).2
  let T := pullB S u
  have ht : ClosedB T L := closedPull S u hs he
  refine ⟨u,he,fun x y => ?_⟩
  rw [← pullCls S u]
  by_cases hg : R x = T x
  · exact (blockIff R T x).mp hg y
  exfalso
  have hgain : GainB R T L := by
    by_cases hsim : SimpleB R T
    · exact gainSimple L hr ht hsim x hg
    exact gainDouble L hr ht hsim
  obtain ⟨a,ha,hL,fixA,z,hz,align⟩ := hgain
  have hv' : a.trans u ∈ pool := by
    refine mem_filter.mpr ⟨mem_univ _,fun w hw => hL _ (he.1 _ hw),?_⟩
    intro w hw
    obtain ⟨k,hk,hkw⟩ := he.2 _ (hL _ hw)
    exact ⟨k,hk,funext fun i => (congrFun hkw (a i)).trans (congrArg w (ha i))⟩
  have hs' (i : E) : i ∈ score (a.trans u) ↔ ∀ j, R j = R i ↔ T (a j) = T (a i) := by
    simp only [score,mem_filter,mem_univ,true_and,blockIff R (pullB S (a.trans u)),
      pullCls,Equiv.trans_apply,T]
  have hh : score u ⊂ score (a.trans u) := by
    constructor
    · intro i hi
      have hi' : R i = T i := (mem_filter.mp hi).2
      rw [hs',fixA i hi']
      intro j
      constructor
      · intro e
        have g := (blockIff R T i).mp hi' j |>.mp e
        rw [fixA j (e.trans (hi'.trans g.symm)),g]
      intro e
      have g := ((blockIff R T i).mp hi' (a j)).mpr e
      have d := fixA (a j) (g.trans (hi'.trans e.symm))
      rw [ha] at d
      exact (congrArg R d).trans g
    intro hsub
    exact hz (mem_filter.mp (hsub ((hs' z).mpr align))).2
  exact (card_lt_card hh).not_ge (hm _ hv')
abbrev Lab := Bit × Bit
abbrev Wd (n : ℕ) := Fin n → Lab
abbrev CodeB (n : ℕ) := AddSubgroup (Wd n)
variable {k n : ℕ}
def detB (x y : Lab) : Bit := x.1*y.2-y.1*x.2
def formB (x y : Wd n) : Bit := ∑ i, detB (x i) (y i)
def OkB (k : ℕ) (C : CodeB n) :=
  Nat.card C = 2^k ∧ (∀ i, ∃ u : C, u.val i ≠ 0) ∧ ∀ u v : C, formB u.val v.val = 0
def wtB (x : Wd n) := (univ.filter fun i => x i ≠ 0).card
def movB (π : Equiv.Perm (Fin n)) (τ : Fin n → (Lab ≃+ Lab)) (x : Wd n) (i : Fin n) :=
  τ i (x (π.symm i))
def IsoB (k n : ℕ) :=
  ∃ (C D : CodeB n) (f : C ≃+ D), OkB k C ∧ OkB k D ∧
    (∀ u, wtB (f u).val = wtB u.val) ∧
    ¬ ∃ (π : Equiv.Perm (Fin n)) (τ : Fin n → (Lab ≃+ Lab)),
      ∀ u : C, movB π τ u.val = (f u).val
def PairB (k n : ℕ) :=
  ∃ (C D : CodeB n) (f : C ≃+ D), OkB k C ∧ OkB k D ∧
    (∀ u, wtB (f u).val = wtB u.val) ∧
    ¬ ∃ (π : Equiv.Perm (Fin n)) (τ : Fin n → (Lab ≃+ Lab)),
      Set.image (movB π τ) (C : Set (Wd n)) = (D : Set (Wd n))

def signB (x : Bit) : ℤ := if x = 0 then 1 else -1
lemma signAdd (x y : Bit) : signB (x+y) = signB x * signB y := by revert x y; decide
lemma signProd (x y : Bit) : signB x * signB y = if x = y then 1 else -1 := by
  revert x y; decide

open Classical in
lemma charsB {G : Type} [AddCommGroup G] [Fintype G] (f : G → Bit)
    (h : ∀ x y, f (x+y) = f x + f y) :
    ∑ x, signB (f x) = if ∀ x, f x = 0 then (Fintype.card G : ℤ) else 0 := by
  split
  next ha => simp [ha,signB]
  next ha =>
    push Not at ha
    obtain ⟨x,hx⟩ := ha
    have e : (∑ y, signB (f (x+y))) = ∑ y, signB (f y) :=
      Equiv.sum_comp (Equiv.addLeft x) (fun y => signB (f y))
    simp only [h,signAdd,← Finset.mul_sum,show signB (f x) = -1 by simp [signB,hx]] at e
    linarith

lemma formLeft (x y z : Wd n) : formB (x+y) z = formB x z + formB y z := by
  simp only [formB,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [detB]; ring
lemma formRight (x y z : Wd n) : formB x (y+z) = formB x y + formB x z := by
  simp only [formB,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [detB]; ring

lemma formPerfect (z : Wd n) : (∀ x, formB x z = 0) ↔ z = 0 := by
  constructor
  · intro h
    funext i
    have hu (v : Lab) : detB v (z i) = 0 := by
      have e := h (fun j => if i = j then v else 0)
      rw [formB,sum_eq_single i] at e
      · simpa using e
      · intro j _ hji; simp [Ne.symm hji,detB]
      · simp
    have a := hu (1,0)
    have b := hu (0,1)
    simp [detB] at a b
    exact Prod.ext b a
  · rintro rfl
    simp [formB,detB]

open Classical in
lemma perpSize (C : CodeB n) :
    ((univ.filter fun x : Wd n => ∀ v : C, formB x v.val = 0).card) * Nat.card C = 4^n := by
  let := Fintype.ofFinite C
  have e : (∑ x : Wd n, ∑ v : C, signB (formB x v.val)) = (Fintype.card (Wd n) : ℤ) := by
    rw [sum_comm]
    simp_rw [fun v : C => charsB (fun x => formB x v.val) (fun x y => formLeft x y v.val)]
    simp [formPerfect,show ∀ v : C, v.val = 0 ↔ v = 0 by intro v; exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩]
  have h (x : Wd n) := charsB (fun v : C => formB x v.val)
    (fun v w => formRight x v.val w.val)
  simp_rw [h] at e
  rw [← sum_filter,sum_const,nsmul_eq_mul] at e
  have hw : Fintype.card (Wd n) = 4^n := by
    simp [Wd,Lab,Bit]
  rw [hw,← Nat.card_eq_fintype_card (α := C)] at e
  exact_mod_cast e

lemma dimBound {C : CodeB n} (hc : OkB k C) : k ≤ n ∧
    (n ≤ k → ∀ x, (∀ v : C, formB x v.val = 0) → x ∈ C) := by
  classical
  let A := univ.filter fun x : Wd n => x ∈ C
  let B := univ.filter fun x : Wd n => ∀ v : C, formB x v.val = 0
  have hs : A ⊆ B := by
    intro x h
    exact mem_filter.mpr ⟨mem_univ _,hc.2.2 ⟨x,(mem_filter.mp h).2⟩⟩
  have ha : A.card = 2^k := by
    have ho : A.card = Nat.card C := by simp [A,Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact ho.trans hc.1
  have hb : B.card * 2^k = 2^(n+n) := by
    rw [← hc.1,show B.card * Nat.card C = 4^n from perpSize C,← two_mul, pow_mul]
    norm_num
  have hle : 2^(k+k) ≤ (2:ℕ)^(n+n) := by
    rw [← hb,pow_add]
    exact Nat.mul_le_mul_right _ (ha ▸ card_le_card hs)
  have hkn : k ≤ n := by
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
    omega
  refine ⟨hkn,fun h x hx => ?_⟩
  obtain rfl := le_antisymm hkn h
  rw [pow_add] at hb
  have he := eq_of_subset_of_card_le hs (by rw [ha]; exact le_of_eq (Nat.eq_of_mul_eq_mul_right (by positivity) hb))
  exact (mem_filter.mp (show x ∈ A by rw [he]; exact mem_filter.mpr ⟨mem_univ _,hx⟩)).2
abbrev Slot (n : ℕ) := Fin n × Fin 3
def tripleB (v : Lab) : Fin 3 → Bit := ![v.1,v.2,v.1+v.2]
def expB (w : Wd n) (i : Slot n) := tripleB (w i.1) i.2
lemma tripleAdd (x y : Lab) (a : Fin 3) :
    tripleB (x+y) a = tripleB x a + tripleB y a := by revert x y a; decide
lemma tripleSum (v : Lab) : ∑ i, tripleB v i = 0 := by revert v; decide
def liftedB (C : CodeB n) : C →+ (Slot n → Bit) where
  toFun x := expB x.val
  map_zero' := by
    funext i
    exact (show ∀ a, tripleB 0 a = 0 by decide) i.2
  map_add' x y := funext fun i => tripleAdd _ _ _
def stdB (n : ℕ) : Blocks (Slot n) where
  atPt x := univ.image (fun a => (x.1,a))
  own x := mem_image.mpr ⟨x.2,mem_univ _,rfl⟩
  eq x y h := by obtain ⟨b,_,rfl⟩ := mem_image.mp h; rfl
  size x := by
    rw [card_image_of_injective _ (fun i j e => congrArg Prod.snd e)]
    decide
lemma stdMem (x y : Slot n) : x ∈ stdB n y ↔ x.1 = y.1 := by
  simp [stdB,Prod.ext_iff,eq_comm]
lemma stdEq (x y : Slot n) : stdB n x = stdB n y ↔ x.1 = y.1 := by
  rw [← (stdB n).cls,stdMem]

def markB (j : Slot n) : Wd n := fun i =>
  if i = j.1 then ![((0,1) : Lab),(1,0),(1,1)] j.2 else 0

lemma markForm (j : Slot n) (x : Wd n) : formB (markB j) x = expB x j := by
  have h : ∀ (i : Fin 3) (v : Lab), detB (![(0,1),(1,0),(1,1)] i) v = tripleB v i := by decide
  rw [formB,sum_eq_single j.1]
  · simp [markB,expB,h]
  · intro i _ hi; simp [markB,hi,detB]
  · simp

lemma markExp (j x : Slot n) :
    expB (markB j) x = (if x = j then 1 else 0) + (if x ∈ stdB n j then 1 else 0) := by
  have h : ∀ (i a : Fin 3),
      tripleB (![(0,1),(1,0),(1,1)] i) a = (if a = i then 1 else 0) + 1 := by decide
  by_cases e : x.1 = j.1
  · simp [expB,markB,e,h,stdMem,Prod.ext_iff]
  have hz : ∀ a, tripleB 0 a = 0 := by decide
  simp [expB,markB,e,hz,stdMem,Prod.ext_iff]

lemma expAdd (x y : Wd n) (a : Slot n) :
    expB (x+y) a = expB x a + expB y a := tripleAdd _ _ _

lemma sumMark (s : Finset (Slot n)) :
    expB (∑ i ∈ s, markB i) = deltaB (stdB n) s ∧
    ∀ x, formB (∑ i ∈ s, markB i) x = ∑ i ∈ s, expB x i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : ∀ a, tripleB 0 a = 0 := by decide
    constructor
    · ext i; simp [expB,deltaB,hz]
    · simp [formB,detB]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    constructor
    · funext i
      rw [expAdd,markExp,ih.1]
      simp only [deltaB,sum_insert ha,mem_insert]
      have h : (if i = a then 1 else 0 : Bit) + (if i ∈ s then 1 else 0) =
          (if i = a ∨ i ∈ s then 1 else 0) := by
        by_cases e : i = a
        · subst i; simp [ha]
        by_cases he : i ∈ s <;> simp [he,e]
      rw [← h]; abel
    · intro x; rw [formLeft,markForm,ih.2,sum_insert ha]

lemma closedExp {C : CodeB n} (hc : OkB k C) (hn : n ≤ k) :
    ClosedB (stdB n) (liftedB C).range := by
  constructor
  · rintro _ ⟨v,rfl⟩ i
    change ∑ x ∈ univ.image (fun a : Fin 3 => (i.1,a)), expB v.val x = 0
    rw [sum_image (fun _ _ _ _ e => congrArg Prod.snd e)]
    exact tripleSum _
  intro s h
  have hd : (∑ i ∈ s, markB i) ∈ C := by
    apply (dimBound hc).2 hn
    intro v
    rw [(sumMark s).2]
    exact h _ ⟨v,rfl⟩
  exact ⟨⟨_,hd⟩,(sumMark s).1⟩
variable {G : Type} [AddCommGroup G] [Fintype G]

-- Orthogonality of binary characters recovers the multiplicity of
-- every bit functional from the total weight on all messages.
open Classical in
omit [DecidableEq E] in
lemma countB (a : G → Bit) (b : E → G → Bit) (ha : ∀ x y, a (x+y) = a x + a y)
    (hb : ∀ i x y, b i (x+y) = b i x + b i y) :
    (∑ x, signB (a x) * ∑ i, signB (b i x)) =
      (Fintype.card { i // b i = a } : ℤ) * Fintype.card G := by
  have aux (i : E) : (∑ x, signB (a x) * signB (b i x)) =
      if b i = a then (Fintype.card G : ℤ) else 0 := by
    have e : (∀ x, a x+b i x = 0) ↔ b i = a := by
      refine ⟨fun h => funext fun x => add_left_cancel ((h x).trans (twoBit _).symm),?_⟩
      intro h x
      rw [h,twoBit]
    simp_rw [← signAdd]
    have h := charsB (fun x => a x + b i x) (by
      intro x y; rw [ha,hb]; abel)
    simpa only [e] using h
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  simp_rw [aux]
  rw [← sum_filter,sum_const,nsmul_eq_mul,Fintype.card_subtype]

omit [DecidableEq E] in
lemma matchB (a b : E → G → Bit) (ha : ∀ i x y, a i (x+y) = a i x + a i y)
    (hb : ∀ i x y, b i (x+y) = b i x + b i y)
    (h : ∀ x, ∑ i, signB (a i x) = ∑ i, signB (b i x)) :
    ∃ u : Equiv.Perm E, ∀ i, b (u i) = a i := by
  classical
  have hc (w : G → Bit) :
      Fintype.card {i // a i = w} = Fintype.card {i // b i = w} := by
    by_cases g : ∀ x y, w (x+y) = w x + w y
    · have e := countB w a g ha
      simp_rw [h] at e
      rw [countB w b g hb] at e
      have hp : 0 < (Fintype.card G : ℤ) := by positivity
      exact_mod_cast mul_right_cancel₀ hp.ne' e.symm
    have e (i : E) : a i ≠ w := fun he => g (he ▸ ha i)
    have f (i : E) : b i ≠ w := fun he => g (he ▸ hb i)
    simp [e,f]
  let m (w : G → Bit) := Fintype.equivOfCardEq (hc w)
  refine ⟨(Equiv.sigmaFiberEquiv a).symm.trans
    ((Equiv.sigmaCongrRight m).trans (Equiv.sigmaFiberEquiv b)),fun i => ?_⟩
  exact (m (a i) ⟨i,rfl⟩).property

lemma sumExp (x : Wd n) : ∑ i, signB (expB x i) = 3*(n:ℤ) - 4*wtB x := by
  have h (u : Lab) : ∑ a : Fin 3, signB (tripleB u a) =
      3 - 4*(if u ≠ 0 then (1:ℤ) else 0) := by revert u; decide
  rw [Fintype.sum_prod_type]
  change ∑ i, ∑ a, signB (tripleB (x i) a) = _
  simp_rw [h]
  rw [sum_sub_distrib,← Finset.mul_sum,← sum_filter,sum_const,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,wtB]
  ring

lemma startingB {C D : CodeB n} (f : C ≃+ D)
    (hw : ∀ x, wtB (f x).val = wtB x.val) :
    ∃ u, CarriesB u (liftedB C).range (liftedB D).range := by
  classical
  let := Fintype.ofFinite C
  obtain ⟨u,h⟩ := matchB (E := Slot n)
    (fun i (x : C) => expB x.val i) (fun i (x : C) => expB (f x).val i)
    (fun i x y => expAdd x.val y.val i)
    (fun i x y => by rw [map_add]; exact expAdd _ _ _)
    (fun x => by rw [sumExp,sumExp,hw])
  refine ⟨u,?_,?_⟩
  · rintro _ ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := f.surjective y
    exact ⟨x,funext fun i => (congrFun (h i) x).symm⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨_,⟨f x,rfl⟩,funext fun i => congrFun (h i) x⟩

def locB (a b : Fin 3) (x : Lab) : Lab := (tripleB x a,tripleB x b)
lemma locInj : ∀ a b : Fin 3, a ≠ b → ∀ x y, locB a b x = locB a b y → x = y := by
  decide
noncomputable def locEqB (a b : Fin 3) (h : a ≠ b) : Lab ≃+ Lab :=
  AddEquiv.ofBijective
    ({ toFun := locB a b
       map_zero' := (show ∀ i j, locB i j 0 = 0 by decide) a b
       map_add' := fun x y => Prod.ext (tripleAdd x y a) (tripleAdd x y b) } : Lab →+ Lab)
    (Finite.injective_iff_bijective.mp (show Function.Injective (locB a b) from
      fun x y => locInj a b h x y))

lemma realizeB (u : Equiv.Perm (Slot n))
    (hu : ∀ x y, stdB n y = stdB n x ↔ stdB n (u y) = stdB n (u x)) :
    ∃ (π : Equiv.Perm (Fin n)) (τ : Fin n → (Lab ≃+ Lab)),
      ∀ x y : Wd n, expB y ∘ u = expB x → movB π τ x = y := by
  let w := u.symm
  have h (x y : Slot n) : (w x).1 = (w y).1 ↔ x.1 = y.1 := by
    simpa only [stdEq,w,Equiv.apply_symm_apply] using hu (w y) (w x)
  let s := fun i : Fin n => (w (i,0)).1
  have hs : Function.Injective s := fun i j e => (h (i,0) (j,0)).mp e
  let q := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hs)
  have he (i : Fin n) : (w (i,0)).2 ≠ (w (i,1)).2 := by
    intro e
    have a : (i,(0:Fin 3)) = (i,1) := w.injective (Prod.ext ((h _ _).mpr rfl) e)
    exact (by decide : (0:Fin 3) ≠ 1) (congrArg Prod.snd a)
  refine ⟨q.symm,fun i => locEqB _ _ (he i),fun x y e => ?_⟩
  have hh (i : Fin n) (a : Fin 3) : tripleB (y i) a =
      tripleB (x (s i)) (w (i,a)).2 := by
    have hx := congrFun e (w (i,a))
    rw [Function.comp_apply,show u (w (i,a)) = (i,a) from u.apply_symm_apply _] at hx
    change _ = tripleB (x (w (i,a)).1) _ at hx
    rw [show (w (i,a)).1 = s i from (h (i,a) (i,0)).mpr rfl] at hx
    exact hx
  funext i
  exact Prod.ext (hh i 0).symm (hh i 1).symm

theorem noPairB (hn : n ≤ k) : ¬ PairB k n := by
  rintro ⟨C,D,f,hc,hd,hw,hne⟩
  obtain ⟨u,hu,hr⟩ := optimizeB (stdB n) (stdB n) (closedExp hc hn) (closedExp hd hn)
    (startingB f hw)
  obtain ⟨π,τ,he⟩ := realizeB u hr
  apply hne
  refine ⟨π,τ,Set.ext fun y => ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨_,⟨v,rfl⟩,hv⟩ := hu.2 _ ⟨(⟨x,hx⟩ : C),rfl⟩
    rw [he _ v.val hv]
    exact v.property
  intro hy
  obtain ⟨x,hx⟩ := hu.1 _ ⟨(⟨y,hy⟩ : D),rfl⟩
  exact ⟨x.val,x.property,he _ _ hx.symm⟩


abbrev V4 := Bit × Bit × Bit × Bit
abbrev V3 := Bit × Bit × Bit

-- Two readings of the same off-diagonal array give a length-four isometry.
def row4 (x : V4) : Wd 4 :=
  let (a,b,c,d) := x
  ![(a+b,a+c+d),(a+b,a+d),(a,c),(b,c)]
def col4 (x : V4) : Wd 4 :=
  let (a,b,c,d) := x
  ![(a+b,a+c),(a,b),(c,a+d),(c,b+d)]

-- Mahmoud, Theorem 5.3(ii), with Z and X as the two basis labels.
def row5 (x : V3) : Wd 5 :=
  let (a,b,c) := x
  ![(a,b),(a,b),(a,c),(a,c),(0,b+c)]
def col5 (x : V3) : Wd 5 :=
  let (a,b,c) := x
  ![(a,b),(a,c),(b,c),(a+c,b+c),(a,0)]

variable {U : Type} [AddCommGroup U]
def SeedB (A : U → Wd n) :=
  (∀ x y, A (x+y) = A x + A y) ∧ (∀ x, A x = 0 → x = 0) ∧
  (∀ i, ∃ x, A x i ≠ 0) ∧ (∀ x y, formB (A x) (A y) = 0)

lemma addRow4 (x y : V4) : row4 (x+y) = row4 x + row4 y := by
  funext i; fin_cases i <;> simp [row4,Prod.ext_iff] <;> constructor <;> abel
lemma addCol4 (x y : V4) : col4 (x+y) = col4 x + col4 y := by
  funext i; fin_cases i <;> simp [col4,add_comm,add_left_comm]
lemma addRow5 (x y : V3) : row5 (x+y) = row5 x + row5 y := by
  funext i; fin_cases i <;> simp [row5,add_comm,add_left_comm]
lemma addCol5 (x y : V3) : col5 (x+y) = col5 x + col5 y := by
  funext i; fin_cases i <;> simp [col5,Prod.ext_iff,add_comm,add_left_comm]

lemma orthRow4 (x y : V4) : formB (row4 x) (row4 y) = 0 := by
  simp [formB,detB,row4,Fin.sum_univ_succ]
  ring_nf
  simp [show (2:Bit) = 0 by decide]
lemma orthCol4 (x y : V4) : formB (col4 x) (col4 y) = 0 := by
  simp [formB,detB,col4,Fin.sum_univ_succ]
  ring_nf
  simp [show (2:Bit) = 0 by decide]
lemma orthRow5 (x y : V3) : formB (row5 x) (row5 y) = 0 := by
  simp [formB,detB,row5,Fin.sum_univ_succ]
  ring_nf
  simp [show (2:Bit) = 0 by decide]
lemma orthCol5 (x y : V3) : formB (col5 x) (col5 y) = 0 := by
  simp [formB,detB,col5,Fin.sum_univ_succ]
  ring_nf
  simp [show (2:Bit) = 0 by decide]

lemma seedRow4 : SeedB row4 := ⟨addRow4,by decide,by decide,orthRow4⟩
lemma seedCol4 : SeedB col4 := ⟨addCol4,by decide,by decide,orthCol4⟩
lemma seedRow5 : SeedB row5 := ⟨addRow5,by decide,by decide,orthRow5⟩
lemma seedCol5 : SeedB col5 := ⟨addCol5,by decide,by decide,orthCol5⟩

lemma wtFour : ∀ x, wtB (col4 x) = wtB (row4 x) := by decide
lemma wtFive : ∀ x, wtB (col5 x) = wtB (row5 x) := by decide
lemma noFitFour : ∀ i, ∃ x, ¬ (row4 x i = 0 ↔ col4 x 0 = 0) := by decide
lemma diffFive : ∀ i j, (∀ x, col5 x i = 0 ↔ col5 x j = 0) → i = j := by decide
variable {r : ℕ}

-- Add independent one-coordinate isotropic lines, as in the preparation
-- audit. Distinct coordinate kernels remain distinct under this padding.
def padB (A : U → Wd n) (r : ℕ) (x : U × (Fin r → Bit)) : Wd (n+r) :=
  fun i => Sum.elim (A x.1) (fun j => (x.2 j,0)) (finSumFinEquiv.symm i)

omit [AddCommGroup U] in
lemma padIn (A : U → Wd n) (x : U × (Fin r → Bit)) (i : Fin n) :
    padB A r x (finSumFinEquiv (.inl i)) = A x.1 i := by simp [padB]
omit [AddCommGroup U] in
lemma padOut (A : U → Wd n) (x : U × (Fin r → Bit)) (j : Fin r) :
    padB A r x (finSumFinEquiv (.inr j)) = (x.2 j,0) := by simp [padB]

lemma seedPad {A : U → Wd n} (h : SeedB A) (r : ℕ) : SeedB (padB A r) := by
  refine ⟨fun x y => ?_,fun x hx => ?_,fun i => ?_,fun x y => ?_⟩
  · funext i
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i <;> simp only [Pi.add_apply,padIn,padOut,Prod.fst_add,Prod.snd_add,h.1]; simp
  · apply Prod.ext
    · apply h.2.1
      funext i
      rw [← padIn A x i,hx]; rfl
    · funext j
      have he := congrFun hx (finSumFinEquiv (.inr j))
      rw [padOut] at he
      exact congrArg Prod.fst he
  · obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i with
    | inl i =>
      obtain ⟨x,hx⟩ := h.2.2.1 i
      exact ⟨(x,0),by rw [padIn]; exact hx⟩
    | inr j => exact ⟨(0,fun _ => 1),by rw [padOut]; simp [Prod.ext_iff]⟩
  rw [formB,← Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type]
  simp only [padIn,padOut]
  have hz : ∀ a b, detB (a,0) (b,0) = 0 := by simp [detB]
  simp only [hz,sum_const_zero,add_zero]
  exact h.2.2.2 _ _

omit [AddCommGroup U] in
lemma padWt (A : U → Wd n) (x : U × (Fin r → Bit)) :
    wtB (padB A r x) = wtB (A x.1) + ∑ j, if x.2 j ≠ 0 then 1 else 0 := by
  unfold wtB
  rw [card_filter,← Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type,card_filter]
  simp only [padIn,padOut,Ne,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,and_true]

def seedHom (A : U → Wd n) (h : SeedB A) : U →+ Wd n where
  toFun := A
  map_add' := h.1
  map_zero' := by
    have e := h.1 0 0
    rw [zero_add] at e
    exact (add_left_cancel ((add_zero _).trans e)).symm

lemma seedInj {A : U → Wd n} (h : SeedB A) : Function.Injective (seedHom A h) := by
  intro x y e
  apply sub_eq_zero.mp
  apply h.2.1
  change seedHom A h (x-y) = _
  rw [map_sub,e,sub_self]

noncomputable def encB {A : U → Wd n} (h : SeedB A) : U ≃+ (seedHom A h).range :=
  AddEquiv.ofBijective (seedHom A h).rangeRestrict
    ⟨fun _ _ e => seedInj h (congrArg Subtype.val e),(seedHom A h).rangeRestrict_surjective⟩

lemma encOk (hk : Nat.card U = 2^k) {A : U → Wd n} (h : SeedB A) :
    OkB k (seedHom A h).range := by
  refine ⟨(Nat.card_congr (encB h).toEquiv).symm.trans hk,fun i => ?_,?_⟩
  · obtain ⟨x,hx⟩ := h.2.2.1 i
    exact ⟨encB h x,hx⟩
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
  exact h.2.2.2 x y

noncomputable def seedEquiv {A B : U → Wd n} (ha : SeedB A) (hb : SeedB B) :=
  (encB ha).symm.trans (encB hb)

lemma seedWeight {A B : U → Wd n} (ha : SeedB A) (hb : SeedB B)
    (hw : ∀ x, wtB (B x) = wtB (A x)) :
    ∀ u, wtB (seedEquiv ha hb u).val = wtB u.val := by
  intro u
  obtain ⟨x,rfl⟩ := (encB ha).surjective u
  rw [seedEquiv,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  exact hw x

lemma tauZero (τ : Lab ≃+ Lab) (x : Lab) : τ x = 0 ↔ x = 0 := by
  rw [← map_zero τ,τ.injective.eq_iff,map_zero]

lemma isoPad (r : ℕ) : IsoB (4+r) (4+r) := by
  have hk : Nat.card (V4 × (Fin r → Bit)) = 2^(4+r) := by
    simp [Nat.card_eq_fintype_card,V4,Bit,pow_add]
  have ha := seedPad seedRow4 r
  have hb := seedPad seedCol4 r
  refine ⟨_,_,seedEquiv ha hb,encOk hk ha,encOk hk hb,seedWeight ha hb (fun x => ?_),?_⟩
  · rw [padWt,padWt,wtFour]
  rintro ⟨π,τ,h⟩
  let j : Fin (4+r) := finSumFinEquiv (.inl 0)
  have he (x : V4) : padB row4 r (x,0) (π.symm j) = 0 ↔ col4 x 0 = 0 := by
    have e := congrFun (h (encB ha (x,0))) j
    rw [seedEquiv,AddEquiv.trans_apply,AddEquiv.symm_apply_apply] at e
    change τ j (padB row4 r (x,0) (π.symm j)) = padB col4 r (x,0) j at e
    rw [← tauZero (τ j),e]
    unfold j
    rw [padIn]
  obtain ⟨i,hi⟩ := finSumFinEquiv.surjective (π.symm j)
  cases i with
  | inl i =>
    obtain ⟨x,hx⟩ := noFitFour i
    have e := he x
    rw [← hi,padIn] at e
    exact hx e
  | inr i =>
    obtain ⟨x,hx⟩ := seedCol4.2.2.1 0
    apply hx
    apply (he x).mp
    rw [← hi,padOut]; rfl

lemma padDistinct (i j : Fin (5+r))
    (h : ∀ x, padB col5 r x i = 0 ↔ padB col5 r x j = 0) : i = j := by
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have e := diffFive i j (fun x => by
        have a := h (x,0)
        rw [padIn,padIn] at a
        exact a)
      rw [e]
    | inr j =>
      obtain ⟨x,hx⟩ := seedCol5.2.2.1 i
      have a := h (x,0)
      rw [padIn,padOut] at a
      exact False.elim (hx (a.mpr rfl))
  | inr i =>
    cases j with
    | inl j =>
      obtain ⟨x,hx⟩ := seedCol5.2.2.1 j
      have a := h (x,0)
      rw [padIn,padOut] at a
      exact False.elim (hx (a.mp rfl))
    | inr j =>
      by_cases e : j = i
      · subst j; rfl
      have a := h (0,fun k => if k = i then 1 else 0)
      rw [padOut,padOut] at a
      simp [e,Prod.ext_iff] at a

lemma pairPad (r : ℕ) : PairB (3+r) (5+r) := by
  have hk : Nat.card (V3 × (Fin r → Bit)) = 2^(3+r) := by
    simp [Nat.card_eq_fintype_card,V3,Bit,pow_add]
  have ha := seedPad seedRow5 r
  have hb := seedPad seedCol5 r
  refine ⟨_,_,seedEquiv ha hb,encOk hk ha,encOk hk hb,seedWeight ha hb (fun x => ?_),?_⟩
  · rw [padWt,padWt,wtFive]
  rintro ⟨π,τ,h⟩
  let i : Fin (5+r) := finSumFinEquiv (.inl 0)
  let j : Fin (5+r) := finSumFinEquiv (.inl 1)
  have hij : i ≠ j := fun e => (by decide : (0:Fin 5) ≠ 1)
    (Sum.inl.inj (finSumFinEquiv.injective e))
  apply hij
  apply π.injective
  apply padDistinct
  intro x
  have he : padB col5 r x ∈ Set.image (movB π τ) ((seedHom _ ha).range : Set (Wd (5+r))) := by
    rw [h]; exact ⟨x,rfl⟩
  obtain ⟨_,⟨y,rfl⟩,e⟩ := he
  change movB π τ (padB row5 r y) = padB col5 r x at e
  rw [← e,movB,movB,tauZero,tauZero,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  unfold i j
  rw [padIn,padIn]
  rfl

theorem gapB (k : ℕ) (hk : 4 ≤ k) :
    IsLeast {n | 0 < n ∧ IsoB k n} k ∧
    ∃ b, IsLeast {n | 0 < n ∧ PairB k n} b ∧ k < b ∧ b ≤ k+2 := by
  classical
  have hi : IsoB k k := by
    have h := isoPad (k-4)
    rwa [show 4+(k-4) = k by omega] at h
  have hp : PairB k (k+2) := by
    have h := pairPad (k-3)
    rwa [show 3+(k-3) = k by omega,show 5+(k-3) = k+2 by omega] at h
  have h : ∃ n, 0 < n ∧ PairB k n := ⟨_,by omega,hp⟩
  refine ⟨⟨⟨by omega,hi⟩,?_⟩,_,Nat.isLeast_find h,?_,Nat.find_min' h ⟨by omega,hp⟩⟩
  · rintro n ⟨_,C,_,_,hc,_⟩
    exact (dimBound hc).1
  exact lt_of_not_ge fun e => noPairB e (Nat.find_spec h).2

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  obtain ⟨hi,b,hb,hs,_⟩ := gapB k hk
  exact ⟨k,b,hi,hb,hs⟩
