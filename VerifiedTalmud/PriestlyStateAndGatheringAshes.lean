import VerifiedTalmud.Catalog
/-! 43a:5–7. Include garments and fitness under readiness. Whether an ordinary priest suffices or a High Priest is required, even the latter must be ready. Consider a ritually pure woman outside the priesthood. Capacity for intentional placement matters here even though the earlier priestly restriction does not apply. -/
namespace Talmud.PriestlyStateAndGatheringAshes
open Catalog

def paragraph5 : List String := ["(במדבר", "יט,", "ז)", "וכבס", "בגדיו", "הכהן", "בכיהונו", "וטמא", "הכהן", "עד", "הערב", "כהן", "בכיהונו", "לדורות"]
def paragraph6 : List String := ["הניחא", "למאן", "דאמר", "לדורות", "בכהן", "הדיוט", "שפיר", "אלא", "למאן", "דאמר", "לדורות", "בכהן", "גדול", "השתא", "כהן", "גדול", "בעינן", "בכיהונו", "מיבעיא", "אין", "מילתא", "דאתיא", "בקל", "וחומר", "טרח", "וכתב", "לה", "קרא"]
def paragraph7 : List String := ["(במדבר", "יט,", "ט)", "ואסף", "איש", "טהור", "את", "אפר", "הפרה", "והניח", "איש", "להכשיר", "את", "הזר", "טהור", "להכשיר", "את", "האשה", "והניח", "מי", "שיש", "בו", "דעת", "להניח", "יצאו", "חרש", "שוטה", "וקטן", "שאין", "בהן", "דעת", "להניח"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev service1301 (highRequired high priest ready : Bool) := priest = true ∧ ready = true ∧ (highRequired = false ∨ high = true)
abbrev gather1301 (pure intentional : Bool) := pure = true ∧ intentional = true

theorem textualCase (r : Bool) :
    ((words.drop 11).take 3 = ["כהן", "בכיהונו", "לדורות"] ∧
     (words.drop 34).take 8 = ["מילתא", "דאתיא", "בקל", "וחומר", "טרח", "וכתב", "לה", "קרא"]) ∧
    (¬ service1301 r true true false ∧ service1301 r true true true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r i : Bool) :
    ((words.drop 52).take 8 = ["איש", "להכשיר", "את", "הזר", "טהור", "להכשיר", "את", "האשה"] ∧
     (words.drop 60).take 6 = ["והניח", "מי", "שיש", "בו", "דעת", "להניח"]) ∧
    (¬ service1301 r false false true ∧ (gather1301 true i ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

end Talmud.PriestlyStateAndGatheringAshes
