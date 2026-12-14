import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 6a:2–3. The verse includes the heir but speaks in the singular; the first flag marks the singular verb. The same reasoning would exempt two heirs redeeming tithe from the fifth, yet partners add it; the second flag marks that accepted law. -/
namespace Talmud.OneHeirSubstitutesOneRedeems
open Catalog

def paragraph2 : List String := ["שאני", "התם", "דאמר", "קרא", "(ויקרא", "כז,", "י)", "אם", "המר", "ימיר", "לרבות", "את", "היורש", "אחד", "ממיר", "ואין", "שנים", "ממירין"]
def paragraph3 : List String := ["מתקיף", "לה", "רב", "יעקב", "מנהר", "פקוד", "אלא", "מעתה", "גבי", "מעשר", "דכתיב", "(ויקרא", "כז,", "לא)", "ואם", "גאל", "יגאל", "לרבות", "את", "היורש", "הכי", "נמי", "אחד", "גואל", "ואין", "שנים", "גואלין"]

def words : List String := paragraph2 ++ paragraph3
abbrev twoMaySubstitute (singularVerb heirIncluded : Bool) := heirIncluded && !singularVerb
abbrev objectionHolds (sameReasoning partnersAddFifth : Bool) := sameReasoning && partnersAddFifth

def inPassage (p : Person) : Bool :=
  if p = «rav-yaakov-of-nehar-pekod» then decide ((words.drop 20).take 4 = ["רב", "יעקב", "מנהר", "פקוד"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-yaakov-of-nehar-pekod» = true ∧
     (words.drop 13).take 5 = ["אחד", "ממיר", "ואין", "שנים", "ממירין"]) ∧
    (twoMaySubstitute true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yaakov-of-nehar-pekod» = true ∧
     (words.drop 38).take 7 = ["הכי", "נמי", "אחד", "גואל", "ואין", "שנים", "גואלין"]) ∧
    (objectionHolds true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.OneHeirSubstitutesOneRedeems
