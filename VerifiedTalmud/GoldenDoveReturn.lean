import VerifiedTalmud.Catalog
/-! 53b:18–19. A true flag is the golden dove he named and a false flag the blessing he had in fact forgotten. The traveller is named only by an abbreviation in this text. The flag records its wings, to which the commandments of Israel are compared. -/
namespace Talmud.GoldenDoveReturn
open Catalog

def paragraph18 : List String := ["רבה", "בב\"ח", "הוה", "קאזל", "בשיירתא", "אכל", "ואשתלי", "ולא", "בריך", "אמר", "היכי", "אעביד", "אי", "אמינא", "להו", "אנשאי", "לברך", "אמרי", "לי", "בריך", "כל", "היכא", "דמברכת", "לרחמנא", "מברכת", "מוטב", "דאמינא", "להו", "אנשאי", "יונה", "דדהבא", "אמר", "להו", "אנטרו", "לי", "דאנשאי", "יונה", "דדהבא", "אזיל", "ובריך", "ואשכח", "יונה", "דדהבא"]
def paragraph19 : List String := ["ומאי", "שנא", "יונה", "דמתילי", "כנסת", "ישראל", "ליונה", "דכתיב", "(תהלים", "סח,", "יד)", "כנפי", "יונה", "נחפה", "בכסף", "ואברותיה", "בירקרק", "חרוץ", "מה", "יונה", "אינה", "ניצולת", "אלא", "בכנפיה", "אף", "ישראל", "אינן", "ניצולין", "אלא", "במצות:"]

def words : List String := paragraph18 ++ paragraph19
abbrev saved (wings : Bool) := wings

theorem textualCase (d b : Bool) :
    ((words.drop 28).take 3 = ["אנשאי", "יונה", "דדהבא"]) ∧
    ((d && !b) = true ↔ d = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> decide

theorem consequence (w : Bool) :
    ((words.drop 61).take 6 = ["מה", "יונה", "אינה", "ניצולת", "אלא", "בכנפיה"]) ∧
    (saved w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.GoldenDoveReturn
