import VerifiedTalmud.Catalog
/-! 4b:17–19. The flag says whether the blood is distinct from the flesh. It combines with its flesh. -/
namespace Talmud.CreepingAnimalBlood
open Catalog

def paragraph17 : List String := ["מיבעי", "ליה", "לכדתניא", "כל", "חלב", "וכל", "דם", "לא", "תאכלו", "מה", "חלב", "מיוחד", "שחלבו", "חלוק", "מבשרו", "ואין", "מצטרפין", "זה", "עם", "זה", "אף", "דם", "שדמו", "חלוק", "מבשרו"]
def paragraph18 : List String := ["אוציא", "דם", "שרצים", "הואיל", "דאין", "דמן", "חלוק", "מבשרן", "מצטרפין"]
def paragraph19 : List String := ["והא", "מהכא", "נפקא", "מהתם", "נפקא", "(ויקרא", "יא,", "כט)", "וזה", "לכם", "הטמא", "לימד", "על", "דם", "השרץ", "והשרץ", "שמצטרפין", "זה", "עם", "זה"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev combines2318 (bloodDistinct : Bool) := !bloodDistinct

theorem textualCase  :
    ((words.drop 9).take 8 = ["מה", "חלב", "מיוחד", "שחלבו", "חלוק", "מבשרו", "ואין", "מצטרפין"]) ∧
    (combines2318 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 9 = ["אוציא", "דם", "שרצים", "הואיל", "דאין", "דמן", "חלוק", "מבשרן", "מצטרפין"]) ∧
    (combines2318 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CreepingAnimalBlood
