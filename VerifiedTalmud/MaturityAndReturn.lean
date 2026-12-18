import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 109a:9-10. The baraita supporting Rav Ashi distinguishes a return during minority from cases with maturity before death.
MODEL: Take the initial divorce as complete. In the first opinion permit the levirate branch if already mature on return or reaching maturity while with him. Exclude coincident maturity and death.
-/
namespace Talmud.MaturityAndReturn
open Catalog

def test (v : Person) (r m d : Nat) := v=«rav-ashi» ∧ (r<d ∧ (m≤r ∨ r<m ∧ m<d))

def attribution10 : List String := ["בד\"א", "שגירשה", "כשהיא", "קטנה", "והחזירה", "כשהיא", "קטנה", "אבל", "גירשה", "כשהיא", "קטנה", "והחזירה", "כשהיא", "גדולה", "אי", "נמי", "החזירה", "כשהיא", "קטנה", "וגדלה", "אצלו", "ומת", "או", "חולצת", "או", "מתייבמת", "משום", "רבי", "אלעזר", "אמרו", "חולצת", "ולא", "מתייבמת"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((attribution10.drop 26).take 3 = ["משום", "רבי", "אלעזר"]) else
  false

theorem criterion (r m d : Nat) :
    (participant «rabbi-elazar-b-shamua» = true) ∧
    (test «rav-ashi» r m d ↔ max r m<d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (r m d k : Nat) (h : test «rav-ashi» r m d) :
    (participant «rabbi-elazar-b-shamua» = true) ∧
    (test «rav-ashi» (r+k) m d ↔ k<d-r) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.MaturityAndReturn
