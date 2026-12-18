import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 6a:4. Rav Safra uses Rav Sheshet’s revocation rule to narrow the kind of judicial error.
MODEL: For the argument suppose error is established and either concerns an explicit teaching or discretionary judgment. Revocation is necessary for the former, without asserting its converse.
-/
namespace Talmud.JudicialErrorElimination
open Catalog

def test (v w : Person) (m d r : Prop) := v=«rav-safra» ∧ w=«rav-sheshet» ∧ ((m ∨ d) ∧ (m → r))

def attribution4 : List String := ["א\"ל", "רב", "ספרא", "לרבי", "אבא", "דטעה", "במאי", "אילימא", "דטעה", "בדבר", "משנה", "והאמר", "רב", "ששת", "א\"ר", "(אמי)", "טעה", "בדבר", "משנה", "חוזר", "אלא", "דטעה", "בשיקול", "הדעת"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution4.drop 3).take 2 = ["לרבי", "אבא"]) else
  if p = «rabbi-ammi» then decide ((attribution4.drop 14).take 2 = ["א\"ר", "(אמי)"]) else
  false

theorem criterion (m d r : Prop) (h : test «rav-safra» «rav-sheshet» m d r) (q : ¬r) :
    (participant «rabbi-abba» = true ∧
     participant «rabbi-ammi» = true) ∧
    (d ∧ ¬m) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-safra»,«rav-sheshet»] at * <;> grind

theorem boundary (d r : Prop) :
    (participant «rabbi-abba» = true ∧
     participant «rabbi-ammi» = true) ∧
    (test «rav-safra» «rav-sheshet» True d r ∧ test «rav-safra» «rav-sheshet» False d r ↔ d ∧ r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-safra»,«rav-sheshet»] at * <;> grind

end Talmud.JudicialErrorElimination
