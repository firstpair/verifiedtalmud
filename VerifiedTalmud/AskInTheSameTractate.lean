import VerifiedTalmud.Catalog
/-! 3b:1–2. Record the rebuke as written. A load on the body is not like an outstretched hand. -/
namespace Talmud.AskInTheSameTractate
open Catalog

def paragraph1 : List String := ["א\"ל", "ר'", "חייא", "לרב", "בר", "פחתי", "לא", "אמינא", "לך", "כי", "קאי", "רבי", "בהא", "מסכתא", "לא", "תשייליה", "במסכתא", "אחריתי", "דילמא", "לאו", "אדעתיה", "דאי", "לאו", "דרבי", "גברא", "רבה", "הוא", "כספתיה", "דמשני", "לך", "שינויא", "דלאו", "שינויא", "הוא"]
def paragraph2 : List String := ["השתא", "מיהת", "שפיר", "משני", "לך", "דתניא", "היה", "טעון", "אוכלין", "ומשקין", "מבעוד", "יום", "והוציאן", "לחוץ", "משחשיכה", "חייב", "לפי", "שאינו", "דומה", "לידו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev rebuked (p : Person) : Option Person := if p = «rabbi-chiyya» then some «rav» else none
abbrev liable (carriedOnBody handOnly : Bool) := carriedOnBody && !handOnly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 2).take 2 = ["חייא", "לרב"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["לרב", "בר", "פחתי"]) else
  if p = «rabi» then decide ((words.drop 10).take 2 = ["קאי", "רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 14).take 4 = ["לא", "תשייליה", "במסכתא", "אחריתי"]) ∧
    (rebuked «rabbi-chiyya» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 49).take 5 = ["חייב", "לפי", "שאינו", "דומה", "לידו:"]) ∧
    (liable true h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AskInTheSameTractate
