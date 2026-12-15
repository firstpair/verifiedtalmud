import VerifiedTalmud.Catalog
/-! 8b:18–21. Use the aligned identification of the abbreviation. Compare these options for a convert’s offering. Limit the comparison to the two burnt offerings and the proposed meal offering. -/
namespace Talmud.PappasInferenceAndTheMealOfferingLimit
open Catalog

def paragraph18 : List String := ["מאי", "שנא", "מנחה", "ושלמים", "דלא", "יצא", "דכתיב", "(במדבר", "טו,", "יד)", "כאשר", "תעשו", "כן", "יעשה", "מה", "אתם", "עולה", "ושלמים", "אף", "גר", "עולה", "ושלמים"]
def paragraph19 : List String := ["א\"כ", "חובתו", "אחת", "מן", "הבהמה", "לא", "תיסגי", "עליה", "בגוויה", "דהכתיב", "כאשר", "תעשו", "כן", "יעשה", "אר\"פ", "יש", "לומר", "לעוף", "איתרבי", "לעולת", "בהמה", "לא", "כל", "שכן"]
def paragraph20 : List String := ["אי", "הכי", "אפילו", "מנחה", "נמי", "מיעט", "קרא", "כן"]
def paragraph21 : List String := ["ועוף", "היכא", "איתרבי", "דת\"ר", "כאשר", "תעשו", "כן", "יעשה", "מה", "אתם", "עולה", "ושלמים", "אף", "הוא", "עולה", "ושלמים", "שנא'", "(במדבר", "טו,", "טו)", "ככם", "כגר", "מנין", "לרבות", "את", "העוף", "ת\"ל", "(במדבר", "טו,", "י)", "אשה", "ריח", "ניחוח", "לה'", "איזה", "דבר", "שכולו", "לה'", "הוי", "אומר", "עולת", "העוף"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
inductive Kind where | birdBurnt | animalBurnt | meal deriving DecidableEq
abbrev included (k : Kind) := k = .birdBurnt ∨ k = .animalBurnt
abbrev interpreter := «rav-pappa»

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 36).take 1 = ["אר\"פ"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 36).take 10 = ["אר\"פ", "יש", "לומר", "לעוף", "איתרבי", "לעולת", "בהמה", "לא", "כל", "שכן"] ∧
     (words.drop 92).take 4 = ["הוי", "אומר", "עולת", "העוף"]) ∧
    (interpreter = «rav-pappa» ∧ included .birdBurnt ∧ included .animalBurnt) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Kind) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 46).take 8 = ["אי", "הכי", "אפילו", "מנחה", "נמי", "מיעט", "קרא", "כן"]) ∧
    (¬ included k ↔ k = .meal) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PappasInferenceAndTheMealOfferingLimit
