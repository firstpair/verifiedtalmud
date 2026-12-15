import VerifiedTalmud.Catalog
/-! 6b:12–13. There even improper sprinkling brings the portions under misuse. The first flag is lesser sanctity; the second improper sprinkling. There sprinkling removes misuse, and one might think improper sprinkling does not; Rabbi Akiva says misuse still applies. The first flag is lesser sanctity; the second improper sprinkling. -/
namespace Talmud.ImproperSprinklingAndMisuse
open Catalog

def paragraph12 : List String := ["ואי", "איתמר", "גבי", "קדשים", "קלים", "הוה", "אמינא", "גבי", "קדשים", "קלים", "הוא", "דאמר", "ר\"ע", "מועלין", "בהן", "דאפילו", "זריקה", "שלא", "כתיקנה", "מייתא", "לידי", "מעילה"]
def paragraph13 : List String := ["אבל", "קדשי", "קדשים", "דלאפוקי", "הוא", "שלא", "כתיקנה", "לא", "מפקא", "מידי", "מעילה", "קמ\"ל"]

def words : List String := paragraph12 ++ paragraph13
abbrev misuse (lesserSanctity improperSprinkling : Bool) : Bool := lesserSanctity || improperSprinkling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 12).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 7 = ["דאפילו", "זריקה", "שלא", "כתיקנה", "מייתא", "לידי", "מעילה"]) ∧
    (misuse true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 22).take 11 = ["אבל", "קדשי", "קדשים", "דלאפוקי", "הוא", "שלא", "כתיקנה", "לא", "מפקא", "מידי", "מעילה"]) ∧
    (misuse false true = true ∧ misuse false false = false ∧ misuse l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ImproperSprinklingAndMisuse
