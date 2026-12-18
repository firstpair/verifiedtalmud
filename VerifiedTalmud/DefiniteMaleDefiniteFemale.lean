import VerifiedTalmud.Catalog
/-! 42a:1–5. The flag says whether the animal’s sex is certain. Only a certain male. -/
namespace Talmud.DefiniteMaleDefiniteFemale
open Catalog

def paragraph1 : List String := ["אלמה", "תניא", "(ויקרא", "כז", "ג)", "הזכר", "ולא", "טומטום", "ואנדרוגינוס", "סמי", "מיכן", "טומטום"]
def paragraph2 : List String := ["ת\"ש", "יכול", "לא", "יהא", "בערך", "איש", "אבל", "יהא", "בערך", "אשה", "ת\"ל", "הזכר", "אם", "נקבה", "ולא", "טומטום", "ואנדרוגינוס", "סמי", "מיכן", "טומטום"]
def paragraph3 : List String := ["ת\"ש", "(ויקרא", "ג,", "א)", "אם", "זכר", "אם", "נקבה", "זכר", "ודאי", "נקבה", "ודאית", "ולא", "טומטום", "ואנדרוגינוס", "סמי", "מיכן", "טומטום"]
def paragraph4 : List String := ["ת\"ש", "הזכר", "ולא", "נקבה", "כשהוא", "אומר", "למטה", "זכר", "שאין", "ת\"ל", "מה", "ת\"ל", "להוציא", "טומטום", "ואנדרוגינוס", "סמי", "מיכן", "טומטום"]
def paragraph5 : List String := ["ת\"ש", "הנעבד", "והמוקצה", "והאתנן", "והמחיר", "וטומטום", "ואנדרוגינוס", "כולן", "מטמאין", "בגדים", "אבית", "הבליעה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev qualifies2269 (definiteSex : Bool) := definiteSex

theorem textualCase  :
    ((words.drop 40).take 7 = ["זכר", "ודאי", "נקבה", "ודאית", "ולא", "טומטום", "ואנדרוגינוס"]) ∧
    (qualifies2269 true = true ∧ qualifies2269 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["הזכר", "ולא", "טומטום", "ואנדרוגינוס"]) ∧
    (qualifies2269 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DefiniteMaleDefiniteFemale
