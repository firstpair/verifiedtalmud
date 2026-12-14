import VerifiedTalmud.Catalog
/-! 19b:1–3. Count the scroll, the hands, the one who immersed that day, the foods and the vessels. Rava infers that hands and vessels were decreed together. A true flag would mark a source able to make a vessel impure. Neither food nor a vessel is such a source, so both cases receive false. -/
namespace Talmud.HandsBeforeVessels
open Catalog

def paragraph1 : List String := ["ונימא", "שאין", "טומאת", "ידים", "וכלים", "במקדש", "אמר", "רב", "יהודה", "אמר", "רב", "ואיתימא", "ר'", "יוסי", "בר'", "חנינא", "ידים", "קודם", "גזירת", "כלים", "נשנו"]
def paragraph2 : List String := ["אמר", "רבא", "והא", "תרוייהו", "בו", "ביום", "גזרו", "דתנן", "הספר", "והידים", "והטבול", "יום", "והאוכלין", "והכלים", "שנטמאו", "במשקין"]
def paragraph3 : List String := ["אלא", "אמר", "רבא", "הנח", "לטומאת", "סכין", "דאפי'", "בחולין", "נמי", "לא", "מטמא", "האי", "סכין", "דנגע", "במאי", "אילימא", "דנגע", "בבשר", "הא", "אין", "אוכל", "מטמא", "כלי", "ואלא", "דנגע", "במחט", "והא", "אין", "כלי", "מטמא", "כלי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev transmits (sourceIsFather : Bool) := sourceIsFather

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 9).take 3 = ["אמר", "רב", "ואיתימא"]) else
  if p = «rava» then decide ((words.drop 22).take 1 = ["רבא"]) else
  false

theorem textualCase (a b c d e : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 8 = ["הספר", "והידים", "והטבול", "יום", "והאוכלין", "והכלים", "שנטמאו", "במשקין"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → a + b + c + d + e = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 55).take 5 = ["הא", "אין", "אוכל", "מטמא", "כלי"] ∧
     (words.drop 63).take 5 = ["והא", "אין", "כלי", "מטמא", "כלי"]) ∧
    (transmits s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HandsBeforeVessels
