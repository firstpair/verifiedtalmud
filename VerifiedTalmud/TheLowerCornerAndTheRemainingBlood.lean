import VerifiedTalmud.Catalog
/-! 64a:1–3. Assume sprinkling. Test placement at or below the line and use of life blood. List the bird sin offering, presentation of meal offerings and disposal of blood remainders in source order. -/
namespace Talmud.TheLowerCornerAndTheRemainingBlood
open Catalog

def paragraph1 : List String := ["שאם", "היזה", "ולא", "מיצה", "כשירה", "ובלבד", "שיתן", "מחוט", "הסיקרא", "ולמטה", "מדם", "הנפש:"]
def paragraph2 : List String := ["שלשה", "דברים", "כו':", "חטאת", "העוף", "הא", "דאמרן"]
def paragraph3 : List String := ["הגשות", "דכתיב", "(ויקרא", "ב,", "ח)", "והגישה", "אל", "(פני)", "המזבח", "שירי", "הדם", "דכתיב", "(ויקרא", "ד,", "ז)", "ואת", "כל", "דם", "הפר", "ישפוך", "אל", "יסוד", "המזבח:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev sufficient (sprinkled low vital : Bool) := sprinkled && low && vital
abbrev services := [(paragraph2.drop 3).take 2, paragraph3.take 1, (paragraph3.drop 9).take 2]

theorem textualCase (l v : Bool) :
    ((words.drop 0).take 12 = ["שאם", "היזה", "ולא", "מיצה", "כשירה", "ובלבד", "שיתן", "מחוט", "הסיקרא", "ולמטה", "מדם", "הנפש:"]) ∧
    (sufficient true l v = true ↔ l = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases v <;> decide

theorem consequence  :
    ((words.drop 12).take 7 = ["שלשה", "דברים", "כו':", "חטאת", "העוף", "הא", "דאמרן"] ∧
     (words.drop 19).take 2 = ["הגשות", "דכתיב"] ∧
     (words.drop 28).take 3 = ["שירי", "הדם", "דכתיב"]) ∧
    (services = [["חטאת","העוף"],["הגשות"],["שירי","הדם"]] ∧ services.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheLowerCornerAndTheRemainingBlood
