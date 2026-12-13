import VerifiedTalmud.Catalog

/-!
Bava Batra 121b:6–11. The account that each person saw their predecessor
implies an overlap. It does not follow that every two contemporaries met.
MODELING: continuous lifetimes on an abstract ordered timeline. The final
point is the narrator's present. No calendar years are assigned to the text.
-/
namespace Talmud.Continuity
open Catalog

abbrev Lives := Person → Nat → Prop

def unbroken (L : Lives) := ∀ p a b t, L p a → L p b → a ≤ t → t ≤ b → L p t

def overlap (L : Lives) (p q : Person) := ∃ t, L p t ∧ L q t

def chain (L : Lives) (start : Person) : List Person → Person → Prop
  | [], last => start = last
  | p :: tail, last => overlap L start p ∧ chain L p tail last

theorem span (L : Lives) (c : unbroken L) (first last : Person) (xs : List Person)
    (h : chain L first xs last) (a b t : Nat) (ha : L first a) (hb : L last b)
    (lo : a ≤ t) (hi : t ≤ b) : ∃ p ∈ first :: xs, L p t := by
  induction xs generalizing first a with
  | nil =>
    change first = last at h
    subst last
    exact ⟨first,by simp,c first a b t ha hb lo hi⟩
  | cons p ps ih =>
    obtain ⟨⟨meet,left,right⟩,rest⟩ := h
    by_cases ht : t ≤ meet
    · exact ⟨first,by simp,c first a meet t ha left lo ht⟩
    obtain ⟨q,hq,hqt⟩ := ih p rest meet right (by omega)
    exact ⟨q,List.mem_cons_of_mem _ hq,hqt⟩

theorem seven (L : Lives) (c : unbroken L)
    (h : chain L adam [metushelach,shem,jacob,amram,«ahijah-the-shilonite»,elijah] elijah)
    (start now t : Nat) (a : L adam start) (e : L elijah now)
    (lo : start ≤ t) (hi : t ≤ now) :
    ∃ p ∈ [adam,metushelach,shem,jacob,amram,«ahijah-the-shilonite»,elijah], L p t :=
  span L c _ _ _ h _ _ _ a e lo hi

def gap : Lives := fun p t =>
  if p ∈ [elijah,«ahijah-the-shilonite»] then t = 2 else t = 0

theorem missing_bridge :
    ∃ L : Lives, unbroken L ∧ L adam 0 ∧ L elijah 2 ∧
      chain L adam [metushelach,shem,jacob,amram] amram ∧
      overlap L «ahijah-the-shilonite» elijah ∧
      ¬ overlap L amram «ahijah-the-shilonite» ∧ (∀ p, ¬ L p 1) := by
  refine ⟨gap,?_,by rfl,by rfl,?_,⟨2,by rfl,by rfl⟩,?_,?_⟩
  · intro p a b t ha hb lo hi
    by_cases h : p ∈ [elijah,«ahijah-the-shilonite»] <;> simp [gap,h] at * <;> omega
  · exact ⟨⟨0,by rfl,by rfl⟩,⟨0,by rfl,by rfl⟩,
      ⟨0,by rfl,by rfl⟩,⟨0,by rfl,by rfl⟩,rfl⟩
  · rintro ⟨t,ha,hb⟩
    change t = 0 at ha
    change t = 2 at hb
    omega
  · intro p
    unfold gap
    split <;> decide

/- The age argument is distinct from the preceding tribal explanation.
   'excluded' concerns age alone. -/
def excluded (speaker : Person) (years : Nat) :=
  speaker = «rav-aha-b-yaakov» ∧ (years < 20 ∨ 60 < years)

def entrants (p : Person) := p = «yair-(son-of-menasseh)» ∨ p = machir

theorem not_only_two (p : Person) (h : entrants p) :
    p ≠ caleb ∧ p ≠ joshua := by
  rcases h with rfl | rfl <;> decide

theorem two_older (ages : Person → Nat)
    (adult : ∀ p, entrants p → 20 ≤ ages p) :
    (∀ p, entrants p → excluded «rav-aha-b-yaakov» (ages p)) ↔
      60 < ages «yair-(son-of-menasseh)» ∧ 60 < ages machir := by
  constructor
  · intro h
    have aux : ∀ p, entrants p → 60 < ages p := by
      intro p hp
      have he := (h p hp).2
      have hd := adult p hp
      omega
    exact ⟨aux _ (.inl rfl),aux _ (.inr rfl)⟩
  · rintro ⟨h,k⟩ p (rfl | rfl)
    · exact ⟨rfl,.inr h⟩
    · exact ⟨rfl,.inr k⟩

theorem boundary (a : Nat) :
    ¬ excluded «rav-aha-b-yaakov» a ↔ 20 ≤ a ∧ a ≤ 60 := by
  simp [excluded]

def minimumMajority (seats n : Nat) := seats < 2*n ∧ ∀ m, seats < 2*m → n ≤ m

theorem majority_odd (k n : Nat) :
    minimumMajority (2*k+1) n ↔ n = k+1 := by
  constructor
  · intro h
    have l := h.1
    have u := h.2 (k+1) (by omega)
    omega
  · rintro rfl
    exact ⟨by omega,by intros; omega⟩

def comparison (teacher subject : Person) (seats weight : Nat) :=
  teacher = «rabbi-nehemiyah» ∧ subject = «yair-(son-of-menasseh)» ∧
    minimumMajority seats weight

theorem yair_weight (n : Nat) :
    comparison «rabbi-nehemiyah» «yair-(son-of-menasseh)» 71 n ↔ n = 36 := by
  simpa [comparison] using majority_odd 35 n
end Talmud.Continuity
