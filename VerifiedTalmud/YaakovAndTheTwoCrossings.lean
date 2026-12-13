import VerifiedTalmud.Catalog
/-! 4a:16–18. The two identifications of an entry add three words apiece. Removing them in order recovers the initial nine words of the verse after normalization. Treat sin as the proposed defeater of an otherwise applicable expectation. In this conditional model eligibility without the expected outcome requires a defeater. Jacob’s fear need not establish that he actually sinned. -/
namespace Talmud.YaakovAndTheTwoCrossings
open Catalog

def paragraph16 : List String := ["כדר'", "יעקב", "בר", "אידי", "דר'", "יעקב", "בר", "אידי", "רמי", "כתיב", "(בראשית", "כח,", "טו)", "והנה", "אנכי", "עמך", "ושמרתיך", "בכל", "אשר", "תלך", "וכתיב", "(בראשית", "לב,", "ח)", "ויירא", "יעקב", "מאד", "אמר", "שמא", "יגרום", "החטא"]
def paragraph17 : List String := ["כדתניא", "(שמות", "טו,", "טז)", "עד", "יעבור", "עמך", "ה'", "עד", "יעבור", "עם", "זו", "קנית"]
def paragraph18 : List String := ["עד", "יעבור", "עמך", "ה'", "זו", "ביאה", "ראשונה", "עד", "יעבור", "עם", "זו", "קנית", "זו", "ביאה", "שנייה", "מכאן", "אמרו", "חכמים", "ראוים", "היו", "ישראל", "ליעשות", "להם", "נס", "בימי", "עזרא", "כדרך", "שנעשה", "להם", "בימי", "יהושע", "בן", "נון", "אלא", "שגרם", "החטא:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def couplet := ((words.drop 35).take 9).map letters
def comment := (words.drop 44).take 15 |>.map letters

def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 24).take 2 = ["ויירא", "יעקב"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 1).take 3 = ["יעקב", "בר", "אידי"]) else
  if p = «ezra» then decide ((words.drop 69).take 1 = ["עזרא"]) else
  if p = «joshua» then decide ((words.drop 74).take 3 = ["יהושע", "בן", "נון"]) else
  false

theorem textualCase  :
    (inPassage «jacob» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «ezra» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 48).take 3 = ["זו", "ביאה", "ראשונה"] ∧
     (words.drop 56).take 3 = ["זו", "ביאה", "שנייה"] ∧
     (words.drop 68).take 2 = ["בימי", "עזרא"] ∧
     (words.drop 73).take 4 = ["בימי", "יהושע", "בן", "נון"]) ∧
    (couplet.length = 9 ∧ comment.take 4 ++ ((comment.drop 7).take 5) = couplet) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e s : Bool) :
    (inPassage «jacob» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «ezra» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 16).take 4 = ["ושמרתיך", "בכל", "אשר", "תלך"] ∧
     (words.drop 28).take 3 = ["שמא", "יגרום", "החטא"] ∧
     (words.drop 62).take 3 = ["ראוים", "היו", "ישראל"] ∧
     (words.drop 77).take 3 = ["אלא", "שגרם", "החטא:"]) ∧
    ((e = true ∧ (e && !s) = false) ↔ e = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.YaakovAndTheTwoCrossings
