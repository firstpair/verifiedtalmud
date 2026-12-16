import VerifiedTalmud.Catalog
/-! 5a:4. The baraita distinguishes recognizing that there was a mistaken ruling from identifying the particular transgression. The test concerns knowledge of the sin. Even with the judges and the existence of an error known, the particular act must be identified on this reading. -/
namespace Talmud.RememberingWhichRulingWasWrong
open Catalog

def words : List String := ["גמ׳", "ת\"ר", "ידעו", "שהורו", "וטעו", "מה", "הורו", "יכול", "יהו", "חייבין", "ת\"ל", "(ויקרא", "ד,", "יד)", "ונודעה", "החטאת", "ולא", "שיודעו", "החוטאין"]

abbrev identified622 (errorKnown particularKnown : Bool) := errorKnown && particularKnown

theorem textualCase  :
    ((words.drop 2).take 5 = ["ידעו", "שהורו", "וטעו", "מה", "הורו"]) ∧
    (identified622 true false = false ∧ identified622 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 14).take 5 = ["ונודעה", "החטאת", "ולא", "שיודעו", "החוטאין"]) ∧
    (identified622 true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RememberingWhichRulingWasWrong
