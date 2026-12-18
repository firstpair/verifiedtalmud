import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 29b:17-21. Abaye distinguishes two cases of payment and priestly liability where Rava cross-applies the prohibitions.
MODEL: In the initial contrast only, j selects the Israelite case. Record prohibition of the payment for sacrifice and priestly liability, respectively. Later qualifications are separate.
-/
namespace Talmud.PaymentAndPriestlyRule
open Catalog

def test (v : Person) (j p l : Prop) := (v=«abaye» ∧ (p ↔ ¬j) ∧ (l ↔ j)) ∨ (v=«rava» ∧ p ∧ l)

def attribution17 : List String := ["ורב", "האי", "תועבה", "מאי", "עביד", "ליה", "מיבעי", "ליה", "כדאביי", "דאמר", "אביי", "זונה", "עובדת", "כוכבים", "אתננה", "אסור"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution17.drop 0).take 2 = ["ורב", "האי"]) else
  false

theorem criterion (j p l : Prop) (q : test «abaye» j p l) :
    (participant «rav» = true) ∧
    (¬test «rava» j p l ∧ (p ↔ ¬l)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (j p l : Prop) (q : test «abaye» j p l) :
    (participant «rav» = true) ∧
    ((test «rava» j True l ↔ j) ∧ (test «rava» j p True ↔ ¬j)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.PaymentAndPriestlyRule
