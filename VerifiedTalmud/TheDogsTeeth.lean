import VerifiedTalmud.Catalog
/-! 83a:8. At her. Already miscarried. -/
namespace Talmud.TheDogsTeeth
open Catalog

def words : List String := ["ההיא", "איתתא", "דעלת", "למיפא", "בההוא", "ביתא", "נבח", "בה", "כלבא", "אמר", "לה", "מריה", "לא", "תיסתפי", "מיניה", "שקולי", "ניביה", "אמרה", "ליה", "שקילי", "טיבותיך", "ושדיא", "אחיזרי", "כבר", "נד", "ולד:"]

abbrev miscarried3696 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 3 = ["נבח", "בה", "כלבא"]) ∧
    (miscarried3696 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 7 = ["שקילי", "טיבותיך", "ושדיא", "אחיזרי", "כבר", "נד", "ולד:"]) ∧
    (miscarried3696 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDogsTeeth
