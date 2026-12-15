import VerifiedTalmud.Catalog
/-! 91b:22–23. No: the verse divides a male lamb from a ram, and “or for the kid of the lambs” teaches that a ewe is not divided from a male lamb. “Or of the goats” teaches that a kid is not divided from a grown goat: both take the libations of a lamb. -/
namespace Talmud.EweAndKidLibationsLikeTheLamb
open Catalog

def paragraph22 : List String := ["או", "לשה", "בכבשים", "מה", "תלמוד", "לאמר", "לפי", "שמצינו", "שחלק", "הכתוב", "בין", "נסכי", "כבש", "לנסכי", "איל", "יכול", "נחלק", "בין", "נסכי", "כבשה", "לנסכי", "רחלה", "תלמוד", "לאמר", "או", "לשה", "בכבשים"]
def paragraph23 : List String := ["או", "בעזים", "מה", "תלמוד", "לאמר", "לפי", "שמצינו", "שחלק", "הכתוב", "בין", "נסכי", "כבש", "לנסכי", "איל", "יכול", "נחלק", "בין", "נסכי", "גדי", "לנסכי", "שעיר", "תלמוד", "לומר", "או", "בעזים"]

def words : List String := paragraph22 ++ paragraph23
abbrev libationClass (animal : String) : String := if animal = "ram" then "ram" else "lamb"

theorem textualCase  :
    ((words.drop 0).take 6 = ["או", "לשה", "בכבשים", "מה", "תלמוד", "לאמר"]) ∧
    (libationClass "ewe" = libationClass "male lamb" ∧ libationClass "ram" ≠ libationClass "male lamb") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 5 = ["או", "בעזים", "מה", "תלמוד", "לאמר"]) ∧
    (libationClass "kid" = libationClass "goat" ∧ libationClass "goat" = "lamb") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EweAndKidLibationsLikeTheLamb
