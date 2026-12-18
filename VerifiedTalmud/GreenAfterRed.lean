import VerifiedTalmud.Catalog
/-! 19b:7–8. The flag says whether red blood came first; green alone from the outset is pure. Green after red is impure, like the fluids of a zav. -/
namespace Talmud.GreenAfterRed
open Catalog

def paragraph7 : List String := ["אי", "הכי", "אם", "אינו", "מטמא", "משום", "כתם", "מטמא", "משום", "משקה", "משום", "רואה", "מבעיא", "ליה"]
def paragraph8 : List String := ["אלא", "ה\"ק", "להו", "נהי", "היכא", "דקא", "חזיא", "דם", "ירוק", "מעיקרא", "לא", "מטמאיתו", "היכא", "דחזיא", "דם", "אדום", "והדר", "חזיא", "דם", "ירוק", "תטמא", "מידי", "דהוה", "אמשקה", "זב", "וזבה"]

def words : List String := paragraph7 ++ paragraph8
abbrev impure2355 (redFirst : Bool) : Bool := redFirst

theorem textualCase  :
    ((words.drop 17).take 9 = ["נהי", "היכא", "דקא", "חזיא", "דם", "ירוק", "מעיקרא", "לא", "מטמאיתו"]) ∧
    (impure2355 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 9 = ["היכא", "דחזיא", "דם", "אדום", "והדר", "חזיא", "דם", "ירוק", "תטמא"]) ∧
    (impure2355 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GreenAfterRed
