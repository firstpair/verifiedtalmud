import VerifiedTalmud.Catalog

namespace Talmud.InscribedStones
open Catalog
set_option autoImplicit false

/-! Sotah 7:5:2–4. Keep the rival identifications of stones,
the later elimination argument, and the two orders of the
numbered clauses in the carriers passage distinct. -/
inductive Location where | camp | altar
def proponent : Location → Person
  | .camp => «rabbi-yehudah-b-ilai»
  | .altar => «rabbi-yose-b-chalafta»

/-- MODELING: the ordinary copying route needs time for daily
access. The alternative explicitly grants extraordinary insight. -/
def available (l : Location) (daily insight : Prop) :=
  match l with
  | .camp => daily
  | .altar => insight

theorem successful_copy (daily insight : Prop) :
    (∀ l, available l daily insight) ↔ daily ∧ insight := by
  constructor
  · exact fun h => ⟨h .camp,h .altar⟩
  · rintro ⟨d,i⟩ l
    cases l <;> assumption

theorem site_not_identified :
    ¬ ∃ f : Prop → Person, ∀ l, f (available l True True) = proponent l := by
  rintro ⟨f,h⟩
  exact (by decide : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta»)
    ((h .camp).symm.trans (h .altar))

inductive Stones where | lodging | submerged | steles | bank
  deriving DecidableEq

def compatible (s : Stones) (hidden underwater moved : Prop) :=
  (s = .lodging → ¬ hidden) ∧ (s = .submerged → ¬ underwater) ∧
  (s = .steles → ¬ moved)

theorem elimination (hidden underwater moved : Prop) :
    (∀ s, compatible s hidden underwater moved → s = .bank) ↔
      hidden ∧ underwater ∧ moved := by
  constructor
  · intro h
    have x := h .lodging
    have y := h .submerged
    have z := h .steles
    simp [compatible] at x y z
    exact ⟨x,y,z⟩
  · rintro ⟨x,y,z⟩ s
    cases s <;> simp [compatible,x,y,z]

inductive Inventory where | initial | expanded

def defender : Inventory → Option Person
  | .initial => none
  | .expanded => some «rebbi-simeon-b-zevida»

def explains (v : Inventory) (h u m : Prop) :=
  ∃ s, (s ≠ .bank ∨ v = .expanded) ∧ compatible s h u m

theorem need_fourth (v : Inventory) (h u m : Prop) :
    explains v h u m ↔ defender v = some «rebbi-simeon-b-zevida» ∨ ¬ (h ∧ u ∧ m) := by
  have k := elimination h u m
  cases v
  · rw [← k]
    simp [explains,defender]
    grind
  · constructor
    · exact fun _ => Or.inl rfl
    · intro _
      exact ⟨.bank,Or.inr rfl,by simp [compatible]⟩

/-- The numerals (3), (2), (1), (4) in the received text
signal a reordering. Do not silently move the clauses. -/
inductive Order where | displayed | translated
inductive Team where | twelve | twentyFour
  deriving DecidableEq

def attributed (o : Order) (t : Team) : Person :=
  match o,t with
  | .displayed,.twelve | .translated,.twentyFour => «rabbi-akiva»
  | _,_ => «shimon-bar-yochai»

def carriers : Team → Nat × Nat
  | .twelve => (8,4)
  | .twentyFour => (16,8)

theorem proportion (t : Team) :
    (carriers t).1 = 2 * (carriers t).2 ∧
    3 * (carriers t).1 = 2 * ((carriers t).1 + (carriers t).2) := by
  cases t <;> decide

theorem authority_swapped (t : Team) :
    attributed .displayed t = «rabbi-akiva» ↔
      attributed .translated t = «shimon-bar-yochai» := by
  cases t <;> decide

theorem no_unique_count (p : Person) (h : p = «rabbi-akiva» ∨ p = «shimon-bar-yochai») :
    ¬ ∃ n : Nat, ∀ o t, attributed o t = p → (carriers t).1 = n := by
  rintro ⟨n,k⟩
  rcases h with rfl | rfl
  · have a := k .displayed .twelve rfl
    have b := k .translated .twentyFour rfl
    simp [carriers] at a b
    omega
  · have a := k .translated .twelve rfl
    have b := k .displayed .twentyFour rfl
    simp [carriers] at a b
    omega

end Talmud.InscribedStones
