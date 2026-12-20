import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8b:11, 8b:12. Restrict attention to a handful first taken with the left hand. Returning it and taking it anew with the right are two separate requirements under this reading. Under one report Yirmeya bar Taḥlifa gives his own answer. The other reading gives the explanation to Yaakov. Preserve the variant explicitly. -/
namespace Talmud.ReturningTheHandfulInMenachot
open Catalog

def paragraph11 : List String := ["בן", "בתירא", "אומר", "מנין", "שאם", "קמץ", "בשמאל", "שיחזיר", "ויקמוץ", "בימין", "ת\"ל", "וקמץ", "משם", "ממקום", "שקמץ", "כבר"]
def paragraph12 : List String := ["איכא", "דאמרי", "הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "איכא", "דאמרי", "א\"ל", "ר'", "יעקב", "לר'", "ירמיה", "בר", "תחליפא", "אסברא", "לך", "לא", "נצרכא", "אלא", "להכשיר", "את", "כל", "עזרה", "כולה", "שלא", "תאמר", "הואיל", "ועולה", "קדשי", "קדשים", "ומנחה", "קדשי", "קדשים", "מה", "עולה", "טעונה", "צפון", "אף", "מנחה", "טעונה", "צפון"]
def words : List String := paragraph11 ++ paragraph12

def restored (left returned right : Bool) := !left || (returned && right)
def solution (other : Bool) : Person :=
  if other then «yaakov-handful-courtyard» else «rav-yirmeyah-b-tahlifa»

def inPassage (p : Person) : Bool :=
  if p = «ben-beteira-handful» then decide ((words.drop 0).take 2 = ["בן", "בתירא"]) else
  if p = «yaakov-handful-courtyard» then decide ((words.drop 28).take 1 = ["יעקב"]) else
  if p = «rav-yirmeyah-b-tahlifa» then decide ((words.drop 30).take 3 = ["ירמיה", "בר", "תחליפא"]) else
  false

theorem twoActs (b r : Bool) :
    (inPassage «ben-beteira-handful» = true ∧
     (words.drop 0).take 10 = ["בן", "בתירא", "אומר", "מנין", "שאם", "קמץ", "בשמאל", "שיחזיר", "ויקמוץ", "בימין"]) ∧
    ((restored true b r = true ↔ b = true ∧ r = true) ∧ restored true b (!b) = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

theorem speakerAndQuestioner (o : Bool) :
    (inPassage «yaakov-handful-courtyard» = true ∧
     inPassage «rav-yirmeyah-b-tahlifa» = true ∧
     (words.drop 16).take 19 = ["איכא", "דאמרי", "הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "איכא", "דאמרי", "א\"ל", "ר'", "יעקב", "לר'", "ירמיה", "בר", "תחליפא", "אסברא", "לך"]) ∧
    ((solution o = «rav-yirmeyah-b-tahlifa» ↔ o = false) ∧ (solution o = «yaakov-handful-courtyard» ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ReturningTheHandfulInMenachot
