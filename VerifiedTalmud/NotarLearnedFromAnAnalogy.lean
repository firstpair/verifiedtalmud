import VerifiedTalmud.Catalog
/-! 5a:12–13. The first flag marks a verbal analogy, the second an explicit verse. Karet for notar has no explicit verse; it rests only on the analogy. The word “sacred” appears both in Leviticus and in Exodus; either source would suffice to punish notar. -/
namespace Talmud.NotarLearnedFromAnAnalogy
open Catalog

def paragraph12 : List String := ["א\"ר", "סימאי", "לעולם", "אל", "תהי", "גזירה", "שוה", "קלה", "בעיניך", "שהרי", "נותר", "אחד", "מגופי", "תורה", "ולא", "לימדו", "הכתוב", "אלא", "מג\"ש"]
def paragraph13 : List String := ["מאי", "היא", "יליף", "קדש", "קדש", "ואוכליו", "עונו", "ישא", "כי", "את", "קדש", "ה'", "חלל", "וכתיב", "(שמות", "כט,", "לד)", "ושרפת", "את", "הנותר", "באש", "כי", "קדש", "וגו'"]

def words : List String := paragraph12 ++ paragraph13
abbrev karetForNotar (verbalAnalogy explicitVerse : Bool) := verbalAnalogy || explicitVerse

def inPassage (p : Person) : Bool :=
  if p = «rebbi-simai» then decide ((words.drop 0).take 2 = ["א\"ר", "סימאי"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-simai» = true ∧
     (words.drop 14).take 5 = ["ולא", "לימדו", "הכתוב", "אלא", "מג\"ש"]) ∧
    (karetForNotar true false = true ∧ karetForNotar false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rebbi-simai» = true ∧
     (words.drop 21).take 3 = ["יליף", "קדש", "קדש"]) ∧
    (karetForNotar a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NotarLearnedFromAnAnalogy
