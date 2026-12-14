import VerifiedTalmud.Catalog
/-! 95a:7–8. The first flag marks meat that was found rather than bought, the second that most shops sell slaughtered meat. Found meat follows the majority; meat bought from an unknown shop is a fixed doubt and is forbidden. Code the butchers as one and the meat eaters as two. Raw meat follows most butchers, cooked meat most meat eaters. No named person appears in these paragraphs. -/
namespace Talmud.NineShopsAndFoundMeat
open Catalog

def paragraph7 : List String := ["תא", "שמע", "תשע", "חנויות", "כולן", "מוכרות", "בשר", "שחוטה", "ואחת", "מוכרת", "בשר", "נבלה", "ולקח", "מאחת", "מהן", "ואינו", "יודע", "מאיזה", "מהן", "לקח", "ספקו", "אסור", "ובנמצא", "הלך", "אחר", "הרוב", "הכא", "נמי", "בנמצא", "ביד", "עובד", "כוכבים"]
def paragraph8 : List String := ["תא", "שמע", "מצא", "בה", "בשר", "(אם", "חי)", "הלך", "אחר", "רוב", "טבחים", "ואם", "מבושל", "הלך", "אחר", "רוב", "אוכלי", "בשר"]

def words : List String := paragraph7 ++ paragraph8
abbrev permitted (found majoritySlaughtered : Bool) := found && majoritySlaughtered
abbrev majorityConsulted (raw cooked : Bool) : Nat := if raw then 1 else if cooked then 2 else 0

theorem textualCase (m : Bool) :
    ((words.drop 22).take 4 = ["ובנמצא", "הלך", "אחר", "הרוב"]) ∧
    (permitted true true = true ∧ permitted false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c : Bool) :
    ((words.drop 44).take 6 = ["מבושל", "הלך", "אחר", "רוב", "אוכלי", "בשר"]) ∧
    (majorityConsulted true c = 1 ∧ majorityConsulted false true = 2) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.NineShopsAndFoundMeat
