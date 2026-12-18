import VerifiedTalmud.Catalog
/-! 18a:11 and 18b:1. The baraita distinguishes wear from disqualifying defects. -/
namespace Talmud.FrayingAndTearingAcrossThePage
open Catalog

def earlier : List String := ["תנו", "רבנן", "היו", "מרושלין", "מסולקין", "משוחקים", "ועבד", "עבודתו", "כשירה", "לבש", "שני", "מכנסים", "שני", "אבנטים", "חסר", "אחת", "יתר", "אחת", "או", "שהיתה", "לו", "רטיה", "על", "מכת", "בשרו", "תחת", "בגדו", "או", "שהיו"]
def later : List String := ["מטושטשין", "או", "מקורעין", "ועבד", "עבודתו", "פסולה"]

abbrev valid1767 (wrongCount barrier soiled torn : Bool) :=
  !(wrongCount || barrier || soiled || torn)
theorem textualCase (c b : Bool) :
    ((earlier.drop 5).take 4 = ["משוחקים","ועבד","עבודתו","כשירה"] ∧
     (earlier.drop 14).take 4 = ["חסר","אחת","יתר","אחת"] ∧
     later.drop 3 = ["ועבד","עבודתו","פסולה"]) ∧
    (valid1767 c b false false = true ↔ c = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide
theorem consequence (c b s t : Bool) :
    (earlier.drop 27 ++ later.take 3 = ["או","שהיו","מטושטשין","או","מקורעין"]) ∧
    (valid1767 c b false false ≠ valid1767 c b s t ↔
      c = false ∧ b = false ∧ (s = true ∨ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> cases s <;> cases t <;> decide

end Talmud.FrayingAndTearingAcrossThePage
