import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25a:10, 25a:11. Test the two hypotheses in the question on Yaakov’s report in Yoḥanan’s name. The requested pattern is permission for the ordinary category and denial for the named exception. Neither constant answer has that pattern. Record the reply as a restriction on the two-place truth table for the quoted passage. This is a textual model only. -/
namespace Talmud.TheExplicitExceptionInPesachim
open Catalog

def paragraph10 : List String := ["א\"ר", "יעקב", "א\"ר", "יוחנן", "בכל", "מתרפאין", "חוץ", "מעצי", "אשירה", "היכי", "דמי", "אי", "נימא", "דאיכא", "סכנה", "אפילו", "עצי", "אשירה", "נמי", "ואי", "דליכא", "סכנה", "אפילו", "כל", "איסורין", "שבתורה", "נמי", "לא"]
def paragraph11 : List String := ["לעולם", "דאיכא", "סכנה", "ואפי'", "הכי", "עצי", "אשירה", "לא", "דתניא", "ר'", "אליעזר", "אומר", "אם", "נאמר", "(דברים", "ו,", "ה)", "בכל", "נפשך", "למה", "נאמר", "בכל", "מאודך", "ואם", "נאמר", "בכל", "מאודך", "למה", "נאמר", "בכל", "נפשך"]
def words : List String := paragraph10 ++ paragraph11

def ordinary (danger : Bool) := danger
def reported (danger tree : Bool) := danger && !tree
def chain := words.take 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-pesachim-25a» then decide ((words.drop 1).take 1 = ["יעקב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  false

theorem twoHornedQuestion (d : Bool) :
    (inPassage «rabbi-yaakov-pesachim-25a» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 9 = ["א\"ר", "יעקב", "א\"ר", "יוחנן", "בכל", "מתרפאין", "חוץ", "מעצי", "אשירה"] ∧
     (words.drop 11).take 8 = ["אי", "נימא", "דאיכא", "סכנה", "אפילו", "עצי", "אשירה", "נמי"] ∧
     (words.drop 19).take 9 = ["ואי", "דליכא", "סכנה", "אפילו", "כל", "איסורין", "שבתורה", "נמי", "לא"]) ∧
    ((ordinary d,ordinary d) ≠ (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem theSpecificReply (d a : Bool) :
    ((words.drop 28).take 8 = ["לעולם", "דאיכא", "סכנה", "ואפי'", "הכי", "עצי", "אשירה", "לא"]) ∧
    (ordinary d ≠ reported d a ↔ d = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

end Talmud.TheExplicitExceptionInPesachim
