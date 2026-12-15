import VerifiedTalmud.Catalog
/-! 22b:6–7. For an otherwise eligible writer, test the mishna’s stated basis of authentication alone. Keep signatures fixed. Competence and intent form the separate question introducing Rav Huna’s reply. -/
namespace Talmud.WritingAndAuthenticationOfTheBill
open Catalog

def paragraph6 : List String := ["מתני׳", "הכל", "כשרין", "לכתוב", "את", "הגט", "אפי'", "חרש", "שוטה", "וקטן", "האשה", "כותבת", "את", "גיטה", "והאיש", "כותב", "את", "שוברו", "שאין", "קיום", "הגט", "אלא", "בחותמיו:"]
def paragraph7 : List String := ["גמ׳", "והא", "לאו", "בני", "דיעה", "נינהו", "אמר", "רב", "הונא"]

def words : List String := paragraph6 ++ paragraph7
abbrev authenticated (_selfWritten signatures : Bool) := signatures

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 30).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 10).take 13 = ["האשה", "כותבת", "את", "גיטה", "והאיש", "כותב", "את", "שוברו", "שאין", "קיום", "הגט", "אלא", "בחותמיו:"]) ∧
    (authenticated true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 18).take 5 = ["שאין", "קיום", "הגט", "אלא", "בחותמיו:"] ∧
     (words.drop 24).take 8 = ["והא", "לאו", "בני", "דיעה", "נינהו", "אמר", "רב", "הונא"]) ∧
    (authenticated true s = authenticated false s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WritingAndAuthenticationOfTheBill
