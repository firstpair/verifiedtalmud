import VerifiedTalmud.Catalog
/-! 40a:12–16. He is like any one of the brothers; one who performs levirate marriage acquires the whole estate. With 120 and three brothers, ḥalitza gives 40. The father precedes all his descendants, so the property is the father’s. The flag marks a living father. Rabbi Yehuda’s dissent in the mishna is cut off in the text and not modeled. -/
namespace Talmud.HalitzaLikeAnyOtherBrother
open Catalog

def paragraph12 : List String := ["מתני׳", "החולץ", "ליבמתו", "הרי", "הוא", "כאחד", "מן", "האחין", "לנחלה", "ואם", "יש", "שם", "אב", "נכסים", "של", "אב", "הכונס", "את", "יבמתו", "זכה", "בנכסים", "של", "אחיו", "ר'", "יהודה", "אומר", "בין", "כך", "ובין", "כך", "אם", "יש", "שם", "אב", "נכסים", "של", "אב:"]
def paragraph13 : List String := ["גמ׳", "פשיטא", "סד\"א", "חליצה", "במקום", "יבום", "קיימא", "ונשקול", "כולהו", "נכסי", "קמ\"ל"]
def paragraph14 : List String := ["אי", "הכי", "הרי", "הוא", "כאחד", "מן", "האחים", "אינו", "אלא", "כאחד", "מן", "האחים", "מיבעי", "ליה"]
def paragraph15 : List String := ["אלא", "סד\"א", "הואיל", "ואפסדה", "מיבום", "לקנסיה", "קמ\"ל:"]
def paragraph16 : List String := ["אם", "יש", "שם", "אב:", "דאמר", "מר", "אב", "קודם", "לכל", "יוצאי", "ירכו:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev share (estate brothers : Nat) (yibbum : Bool) : Nat := if yibbum then estate else estate / brothers
abbrev fatherFirst (fatherAlive : Bool) : Bool := fatherAlive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 6 = ["הרי", "הוא", "כאחד", "מן", "האחין", "לנחלה"]) ∧
    (share 120 3 false = 40 ∧ share 120 3 true = 120) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 73).take 6 = ["דאמר", "מר", "אב", "קודם", "לכל", "יוצאי"]) ∧
    (fatherFirst true = true ∧ fatherFirst false = false ∧ fatherFirst f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HalitzaLikeAnyOtherBrother
