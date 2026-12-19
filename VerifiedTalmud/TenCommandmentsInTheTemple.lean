import VerifiedTalmud.Catalog
/-! 12a:4. Yes. The Shema passages. -/
namespace Talmud.TenCommandmentsInTheTemple
open Catalog

def words : List String := ["וקורין", "עשרת", "הדברות", "שמע", "והיה", "אם", "שמוע", "ויאמר", "אמת", "ויציב", "ועבודה", "וברכת", "כהנים."]

abbrev decalogue3680 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["וקורין", "עשרת", "הדברות"]) ∧
    (decalogue3680 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["שמע", "והיה", "אם", "שמוע", "ויאמר"]) ∧
    (decalogue3680 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenCommandmentsInTheTemple
