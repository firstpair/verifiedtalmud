import VerifiedTalmud.Catalog
/-! 136a:18. The first flag marks death within thirty days, the second certainty that the baby was carried to term. The first flag marks that the months were completed, the second the birth. -/
namespace Talmud.MourningAChildWhoseMonthsWereFull
open Catalog

def words : List String := ["בריה", "דרב", "דימי", "בר", "יוסף", "אתיליד", "ליה", "ההוא", "ינוקא", "בגו", "תלתין", "יומין", "שכיב", "יתיב", "קמתאביל", "עילויה", "אמר", "ליה", "אבוה", "צוורוניתא", "קבעית", "למיכל", "אמר", "ליה", "קים", "לי", "ביה", "שכלו", "לו", "חדשיו"]

abbrev mournsInfant (diedWithinThirty knownFullTerm : Bool) := !diedWithinThirty || knownFullTerm
abbrev viableBirth (monthsCompleted born : Bool) := monthsCompleted && born

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi-b-yosef» then decide ((words.drop 1).take 4 = ["דרב", "דימי", "בר", "יוסף"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-dimi-b-yosef» = true ∧
     (words.drop 9).take 4 = ["בגו", "תלתין", "יומין", "שכיב"]) ∧
    (mournsInfant true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-dimi-b-yosef» = true ∧
     (words.drop 24).take 6 = ["קים", "לי", "ביה", "שכלו", "לו", "חדשיו"]) ∧
    (viableBirth true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MourningAChildWhoseMonthsWereFull
