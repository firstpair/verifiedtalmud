import VerifiedTalmud.Catalog
/-! 30b:10–11. The verse joins branch and fruit. The flag records that a branch is put forth every day. One example is shown for ready loaves and one for fine garments. Truffles and mushrooms are counted together as the first. -/
namespace Talmud.GamlielDailyFruit
open Catalog

def paragraph10 : List String := ["ותו", "יתיב", "רבן", "גמליאל", "וקא", "דריש", "עתידים", "אילנות", "שמוציאין", "פירות", "בכל", "יום", "שנאמר", "(יחזקאל", "יז,", "כג)", "ונשא", "ענף", "ועשה", "פרי", "מה", "ענף", "בכל", "יום", "אף", "פרי", "בכל", "יום", "ליגלג", "עליו", "אותו", "תלמיד", "אמר", "והכתיב", "אין", "כל", "חדש", "תחת", "השמש", "א\"ל", "בא", "ואראך", "דוגמתם", "בעולם", "הזה", "נפק", "אחוי", "ליה", "צלף"]
def paragraph11 : List String := ["ותו", "יתיב", "רבן", "גמליאל", "וקא", "דריש", "עתידה", "ארץ", "ישראל", "שתוציא", "גלוסקאות", "וכלי", "מילת", "שנאמר", "(תהלים", "עב,", "טז)", "יהי", "פסת", "בר", "בארץ", "ליגלג", "עליו", "אותו", "תלמיד", "ואמר", "אין", "כל", "חדש", "תחת", "השמש", "אמר", "ליה", "בא", "ואראך", "דוגמתן", "בעולם", "הזה", "נפק", "אחוי", "ליה", "כמיהין", "ופטריות", "ואכלי", "מילת", "נברא", "בר", "קורא:"]

def words : List String := paragraph10 ++ paragraph11
abbrev fruitDaily (branchDaily : Bool) := branchDaily

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 2).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 20).take 8 = ["מה", "ענף", "בכל", "יום", "אף", "פרי", "בכל", "יום"]) ∧
    (fruitDaily b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (l g : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 87).take 5 = ["נפק", "אחוי", "ליה", "כמיהין", "ופטריות"] ∧
     (words.drop 94).take 3 = ["נברא", "בר", "קורא:"]) ∧
    (l = 1 → g = 1 → l + g = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GamlielDailyFruit
