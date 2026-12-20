import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.ReturningTheHandfulInMenachot
/-! 63a:5, 63a:6. Compare the complete paragraphs. The rule is identical before the scriptural quotation. Menachot includes the additional word וקמץ just before משם. Allow the two versions to vary separately. Both have a self-answer by Yirmeya bar Taḥlifa. Zevachim names Akiva where Menachot names Yaakov in the alternative. Compare transmitted names without resolving the variant. -/
namespace Talmud.ReturningTheHandfulInZevachim
open Catalog

def paragraph5 : List String := ["בן", "בתירא", "אומר", "מנין", "שאם", "קמץ", "בשמאל", "שיחזיר", "ויקמוץ", "בימין", "ת\"ל", "משם", "ממקום", "שקמץ", "כבר"]
def paragraph6 : List String := ["איכא", "דאמרי", "הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "איכא", "דאמרי", "א\"ל", "ר'", "עקיבא", "לר'", "ירמיה", "בר", "תחליפא", "אסברא", "לך", "לא", "נצרכא", "אלא", "להכשיר", "כל", "העזרה", "כולה"]
def words : List String := paragraph5 ++ paragraph6

def otherWords := ReturningTheHandfulInMenachot.paragraph11
def answerer (other : Bool) : Person :=
  if other then «rabbi-akiva» else «rav-yirmeyah-b-tahlifa»

def inPassage (p : Person) : Bool :=
  if p = «ben-beteira-handful» then decide ((words.drop 0).take 2 = ["בן", "בתירא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 27).take 1 = ["עקיבא"]) else
  if p = «rav-yirmeyah-b-tahlifa» then decide ((words.drop 29).take 3 = ["ירמיה", "בר", "תחליפא"]) else
  false

theorem oneWordInQuotation :
    (inPassage «ben-beteira-handful» = true ∧
     (words.drop 0).take 15 = ["בן", "בתירא", "אומר", "מנין", "שאם", "קמץ", "בשמאל", "שיחזיר", "ויקמוץ", "בימין", "ת\"ל", "משם", "ממקום", "שקמץ", "כבר"]) ∧
    (otherWords = paragraph5.take 11 ++ ["וקמץ"] ++ paragraph5.drop 11 ∧ otherWords.length = paragraph5.length + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem agreementOfAttributions (z m : Bool) :
    (inPassage «rav-yirmeyah-b-tahlifa» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 19 = ["איכא", "דאמרי", "הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "איכא", "דאמרי", "א\"ל", "ר'", "עקיבא", "לר'", "ירמיה", "בר", "תחליפא", "אסברא", "לך"]) ∧
    (answerer z = ReturningTheHandfulInMenachot.solution m ↔ z = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> cases m <;> decide

end Talmud.ReturningTheHandfulInZevachim
