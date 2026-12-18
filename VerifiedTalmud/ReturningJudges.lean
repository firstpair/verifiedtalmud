import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 8a:13-15. Ulla attributes the larger panel to concern about rumors. Rava invokes honor after a panel of twenty-three dispersed.
MODEL: Model when the stated explanation supplies a reason for the larger panel, isolating the two triggering circumstances.
-/
namespace Talmud.ReturningJudges
open Catalog

def test (v : Person) (publicity prior : Prop) := (v=«ulla» ∧ publicity) ∨ (v=«rava» ∧ prior)

def attribution14 : List String := ["אמר", "עולא", "בחוששין", "ללעז", "קמיפלגי", "רבי", "מאיר", "סבר", "אין", "חוששין", "ללעז", "ורבנן", "סברי", "חוששין", "ללעז"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution14.drop 5).take 2 = ["רבי", "מאיר"]) else
  false

theorem independence (p q : Prop) :
    (participant «rabbi-meir» = true) ∧
    ((test «ulla» p q ↔ test «rava» p q) ↔ (p ↔ q)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«ulla»,«rava»] at * <;> grind

theorem history (p : Prop) :
    (participant «rabbi-meir» = true) ∧
    (test «rava» p True ∧ ¬test «rava» p False ∧ (test «ulla» p True ↔ test «ulla» p False)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«ulla»,«rava»] at * <;> grind

end Talmud.ReturningJudges
