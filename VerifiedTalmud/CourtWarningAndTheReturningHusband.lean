import VerifiedTalmud.Catalog
/-! 27a:7–9. Assume an otherwise valid warning and the remaining conditions. The sages require one actor for both steps. Yose allows a court warning followed by the husband bringing her. The relaxation concerns who issued the warning. Both accounts still require the husband for the later step. -/
namespace Talmud.CourtWarningAndTheReturningHusband
open Catalog

def paragraph7 : List String := ["ואלו", "שב\"ד", "כו'", "ת\"ר", "איש", "מה", "ת\"ל", "איש", "איש", "לרבות", "אשת", "חרש", "ואשת", "שוטה", "ואשת", "שעמום", "ושהלך", "בעלה", "למדינת", "הים", "ושהיה", "חבוש", "בבית", "האסורין", "שב\"ד", "מקנין", "להן", "לפוסלן", "מכתובתן"]
def paragraph8 : List String := ["יכול", "אף", "להשקותן", "ת\"ל", "(במדבר", "ה,", "טו)", "והביא", "האיש", "את", "אשתו", "ר'", "יוסי", "אומר", "אף", "להשקותה", "ולכשיצא", "בעלה", "מבית", "האסורין", "ישקנה"]
def paragraph9 : List String := ["במאי", "קא", "מיפלגי", "רבנן", "סברי", "בעינן", "וקינא", "והביא", "ור'", "יוסי", "סבר", "לא", "בעינן", "וקינא", "והביא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev eligible1942 (sameRequired court husbandBrings : Bool) := husbandBrings && (!sameRequired || !court)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 40).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (c b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 24).take 5 = ["שב\"ד", "מקנין", "להן", "לפוסלן", "מכתובתן"] ∧
     (words.drop 45).take 5 = ["ולכשיצא", "בעלה", "מבית", "האסורין", "ישקנה"]) ∧
    (eligible1942 true c b ≠ eligible1942 false c b ↔ c = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence (c b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 53).take 5 = ["רבנן", "סברי", "בעינן", "וקינא", "והביא"] ∧
     (words.drop 61).take 4 = ["לא", "בעינן", "וקינא", "והביא"]) ∧
    (eligible1942 false c b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

end Talmud.CourtWarningAndTheReturningHusband
