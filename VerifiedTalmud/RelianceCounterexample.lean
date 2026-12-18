import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 16a:15-17. Rava distinguishes reliance on a seller expected to secure title from reliance on an uncertain inheritance or catch.
MODEL: Test when the analogy fails on the proposed reliance dimension alone.
-/
namespace Talmud.RelianceCounterexample
open Catalog

def test (v : Person) (title future : Prop) := v=«rava» ∧ title ∧ ¬future

def attribution15 : List String := ["מתיב", "רב", "ששת", "מה", "שאירש", "מאבא", "מכור", "לך", "מה", "שתעלה", "מצודתי", "מכור", "לך", "לא", "אמר", "כלום", "מה", "שאירש", "מן", "אבא", "היום", "מכור", "לך", "מה", "שתעלה", "מצודתי", "היום", "מכור", "לך", "דבריו", "קיימין"]
def attribution16 : List String := ["אמר", "רמי", "בר", "חמא", "הא", "גברא", "והא", "תיובתא"]

def participant (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((attribution15.drop 1).take 2 = ["רב", "ששת"]) else
  if p = «rami-b-hama» then decide ((attribution16.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem same (r : Prop) :
    (participant «rav-sheshet» = true ∧
     participant «rami-b-hama» = true) ∧
    (¬test «rava» r r) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem alternatives (t x y : Prop) :
    (participant «rav-sheshet» = true ∧
     participant «rami-b-hama» = true) ∧
    (test «rava» t (x ∨ y) ↔ test «rava» t x ∧ test «rava» t y) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.RelianceCounterexample
