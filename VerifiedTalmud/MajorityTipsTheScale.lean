import VerifiedTalmud.Catalog
/-! 40b:1–2. Count merits and debts as numbers that start equal. Let t be the total of merits m and debts d. Rabbi Elazar son of Rabbi Shimon applies the same test to the world and to the individual. -/
namespace Talmud.MajorityTipsTheScale
open Catalog

def paragraph1 : List String := ["יראה", "אדם", "עצמו", "כאילו", "חציו", "חייב", "וחציו", "זכאי", "עשה", "מצוה", "אחת", "אשריו", "שהכריע", "עצמו", "לכף", "זכות", "עבר", "עבירה", "אחת", "אוי", "לו", "שהכריע", "את", "עצמו", "לכף", "חובה", "שנאמר", "(קהלת", "ט,", "יח)", "וחוטא", "אחד", "יאבד", "טובה", "הרבה", "בשביל", "חטא", "יחידי", "שחטא", "אובד", "ממנו", "טובות", "הרבה"]
def paragraph2 : List String := ["ר'", "אלעזר", "בר'", "שמעון", "אומר", "לפי", "שהעולם", "נידון", "אחר", "רובו", "והיחיד", "נידון", "אחר", "רובו", "עשה", "מצוה", "אחת", "אשריו", "שהכריע", "את", "עצמו", "ואת", "כל", "העולם", "לכף", "זכות", "עבר", "עבירה", "אחת", "אוי", "לו", "שהכריע", "את", "עצמו", "ואת", "כל", "העולם", "לכף", "חובה", "שנאמר", "וחוטא", "אחד", "כו'", "בשביל", "חטא", "יחידי", "שעשה", "זה", "אבד", "ממנו", "ומכל", "העולם", "טובה", "הרבה"]

def words : List String := paragraph1 ++ paragraph2


def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 44).take 3 = ["אלעזר", "בר'", "שמעון"]) else
  false

theorem textualCase (m d : Nat) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 3).take 5 = ["כאילו", "חציו", "חייב", "וחציו", "זכאי"] ∧
     (words.drop 8).take 8 = ["עשה", "מצוה", "אחת", "אשריו", "שהכריע", "עצמו", "לכף", "זכות"]) ∧
    (m = d → d < m + 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m d t : Nat) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 48).take 9 = ["לפי", "שהעולם", "נידון", "אחר", "רובו", "והיחיד", "נידון", "אחר", "רובו"]) ∧
    (m + d = t → (d < m ↔ t < 2*m)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MajorityTipsTheScale
