import VerifiedTalmud.Catalog
/-! 23b:1–7. The opening agreement with Rabbi Elazar son of Rabbi Shimon concerns the preceding mixed-interest offering. For the individual contrasts track the whole-burning rule, permission regarding corpse impurity and eligibility for the most sacred portions among Aaron’s descendants. Treat the separate lineage comparison as distinguishing priest and offspring. Take the general affliction rule first and the specific hair requirement second. The baraita includes both sexes in the former and restricts the latter. -/
namespace Talmud.ThreeContrastsInPriestlyLaw
open Catalog

def paragraph1 : List String := ["ואפי'", "רבנן", "לא", "פליגי", "עליה", "דר'", "אלעזר", "בר'", "שמעון", "אלא", "במנחת", "חוטא", "של", "כהנים", "דבת", "הקרבה", "היא", "אבל", "בהא", "אפי'", "רבנן", "מודו"]
def paragraph2 : List String := ["בת", "ישראל", "הנשואה", "וכו'", "מ\"ט", "דאמר", "קרא", "(ויקרא", "ו,", "טז)", "וכל", "מנחת", "כהן", "כליל", "תהיה", "לא", "תאכל", "כהן", "ולא", "כהנת"]
def paragraph3 : List String := ["כהנת", "מתחללת", "כהן", "אין", "מתחלל", "מנלן", "דאמר", "קרא", "(ויקרא", "כא,", "טו)", "ולא", "יחלל", "זרעו", "בעמיו", "זרעו", "מתחלל", "והוא", "אינו", "מתחלל"]
def paragraph4 : List String := ["כהנת", "מטמאה", "כו'", "מ\"ט", "אמר", "קרא", "(ויקרא", "כא,", "א)", "אמור", "אל", "הכהנים", "בני", "אהרן", "בני", "אהרן", "ולא", "בנות", "אהרן"]
def paragraph5 : List String := ["כהן", "אוכל", "בקדשי", "קדשים", "דכתיב", "(ויקרא", "ו,", "יא)", "כל", "זכר", "בבני", "אהרן", "יאכלנה"]
def paragraph6 : List String := ["ומה", "בין", "איש", "כו'", "ת\"ר", "איש", "אין", "לי", "אלא", "איש", "אשה", "מנין", "כשהוא", "אומר", "(ויקרא", "יג,", "מה)", "והצרוע", "אשר", "בו", "הרי", "כאן", "שנים"]
def paragraph7 : List String := ["א\"כ", "מה", "ת\"ל", "איש", "לענין", "שלמטה", "איש", "פורע", "וכו'"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
def context23bp1 : List String := ["ואפי'", "רבנן", "לא", "פליגי", "עליה", "דר'", "אלעזר", "בר'", "שמעון", "אלא", "במנחת", "חוטא", "של", "כהנים", "דבת", "הקרבה", "היא", "אבל", "בהא", "אפי'", "רבנן", "מודו"]
def context23bp4 : List String := ["כהנת", "מטמאה", "כו'", "מ\"ט", "אמר", "קרא", "(ויקרא", "כא,", "א)", "אמור", "אל", "הכהנים", "בני", "אהרן", "בני", "אהרן", "ולא", "בנות", "אהרן"]
def context23ap9 : List String := ["הניחא", "לר\"א", "דאית", "ליה", "האי", "סברא", "אלא", "לרבנן", "דלית", "להו", "האי", "סברא", "מא\"ל", "דעבדי", "להו", "כר\"א", "בר\"ש", "דתניא", "רבי", "אלעזר", "בר\"ש", "אומר", "הקומץ", "קרב", "בעצמו", "והשירים", "מתפזרים", "על", "בית", "הדשן"]
def parts (male : Bool) := (male, !male, male)
def skinRules (male : Bool) := (true, male)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((context23bp1.drop 5).take 4 = ["דר'", "אלעזר", "בר'", "שמעון"]) else
  if p = «aaron» then decide ((context23bp4.drop 12).take 2 = ["בני", "אהרן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 0).take 4 = ["ואפי'", "רבנן", "לא", "פליגי"] ∧
     (words.drop 17).take 5 = ["אבל", "בהא", "אפי'", "רבנן", "מודו"] ∧
     (words.drop 39).take 3 = ["כהן", "ולא", "כהנת"] ∧
     (words.drop 57).take 5 = ["זרעו", "מתחלל", "והוא", "אינו", "מתחלל"] ∧
     (words.drop 76).take 5 = ["בני", "אהרן", "ולא", "בנות", "אהרן"] ∧
     (words.drop 89).take 5 = ["כל", "זכר", "בבני", "אהרן", "יאכלנה"]) ∧
    (((context23ap9.drop 22).take 8 = ["הקומץ", "קרב", "בעצמו", "והשירים", "מתפזרים", "על", "בית", "הדשן"]) ∧ ((parts m).1 = (parts m).2.2 ∧ (parts m).1 ≠ (parts m).2.1 ∧ ((parts m).1 = true ↔ m = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 99).take 7 = ["איש", "אין", "לי", "אלא", "איש", "אשה", "מנין"] ∧
     (words.drop 111).take 6 = ["והצרוע", "אשר", "בו", "הרי", "כאן", "שנים"] ∧
     (words.drop 121).take 4 = ["לענין", "שלמטה", "איש", "פורע"]) ∧
    (skinRules m = (true,false) ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ThreeContrastsInPriestlyLaw
