import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BackwardBlemish
open Catalog
set_option autoImplicit false

def dispute (asker respondent : Person) (start finish payment : Nat) :=
  asker = «pinehas-the-brother-of-mar-shmuel» ∧ respondent = «shmuel-(amora)» ∧
  start ≤ payment ∧ ¬finish ≤ payment

def attribution7 : List String := ["ואי", "מיכן", "ולהבא", "הוי", "מומא", "לא", "מעיל", "מאי", "קרי", "שמואל", "עליה", "(ישעיהו", "לג,", "כג)", "פסחים", "בזזו", "(בוז):"]

def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((attribution7.drop 11).take 1 = ["(ישעיהו"]) else
  false

theorem earlier_payment (a b t : Nat) :
    (participant «isaiah» = true) ∧
    (dispute «pinehas-the-brother-of-mar-shmuel» «shmuel-(amora)» a b t ↔
    a ≤ t ∧ t < b) := by
  refine ⟨by decide, ?_⟩
  simp [dispute]

theorem possible_iff (a b : Nat) :
    (participant «isaiah» = true) ∧
    ((∃ t, dispute «pinehas-the-brother-of-mar-shmuel» «shmuel-(amora)» a b t) ↔ a < b) := by
  refine ⟨by decide, ?_⟩
  have criterion := fun t => (earlier_payment a b t).2
  simp only [criterion]
  constructor
  · rintro ⟨t,h⟩
    omega
  · exact fun h => ⟨a,Nat.le_refl _,h⟩

theorem exact_offsets (a b k : Nat) :
    (participant «isaiah» = true) ∧
    (dispute «pinehas-the-brother-of-mar-shmuel» «shmuel-(amora)» a b (a+k) ↔ k < b-a) := by
  refine ⟨by decide, ?_⟩
  rw [(earlier_payment a b (a+k)).2]
  omega

end Talmud.BackwardBlemish
