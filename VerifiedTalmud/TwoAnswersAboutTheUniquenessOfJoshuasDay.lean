import VerifiedTalmud.Catalog
/-! 25a:10. Joshua is cited for the event. Duration and the hailstones are offered as separate ways to maintain uniqueness. Limit the comparison to the two features offered here. Failure of these replies does not exclude other distinctions. -/
namespace Talmud.TwoAnswersAboutTheUniquenessOfJoshuasDay
open Catalog

def words : List String := ["מיתיבי", "ולא", "היה", "כיום", "ההוא", "לפניו", "ואחריו", "איבעית", "אימא", "שעות", "הוא", "דלא", "הוו", "נפיש", "כולי", "האי", "ואיבעית", "אימא", "אבני", "ברד", "לא", "הוו", "דכתיב", "(יהושע", "י,", "יא)", "ויהי", "בנוסם", "מפני", "בני", "ישראל", "הם", "במורד", "בית", "חורון", "וה'", "השליך", "עליהם", "אבנים", "גדולות", "מן", "השמים", "עד", "עזקה", "וימותו"]

abbrev distinguished72 (fewerHours lackedHail : Bool) := fewerHours || lackedHail

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 23).take 1 = ["(יהושע"]) else
  false

theorem textualCase  :
    (inPassage «joshua» = true ∧
     (words.drop 1).take 6 = ["ולא", "היה", "כיום", "ההוא", "לפניו", "ואחריו"] ∧
     (words.drop 7).take 9 = ["איבעית", "אימא", "שעות", "הוא", "דלא", "הוו", "נפיש", "כולי", "האי"] ∧
     (words.drop 16).take 6 = ["ואיבעית", "אימא", "אבני", "ברד", "לא", "הוו"]) ∧
    (distinguished72 true false = true ∧ distinguished72 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h s : Bool) :
    (inPassage «joshua» = true ∧
     (words.drop 18).take 4 = ["אבני", "ברד", "לא", "הוו"] ∧
     (words.drop 36).take 6 = ["השליך", "עליהם", "אבנים", "גדולות", "מן", "השמים"]) ∧
    (distinguished72 h s = false ↔ h = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.TwoAnswersAboutTheUniquenessOfJoshuasDay
