import VerifiedTalmud.Catalog
/-! 46b:11. Compare the original preposition with the proposed reading up to the nose. Compare the repeated facial description including both the transmitted and proposed readings. -/
namespace Talmud.RepeatedCorrectionOfTheNosePhrase
open Catalog

def words : List String := ["מיתיבי", "יכיר", "זו", "הכרת", "פנים", "ואיזו", "היא", "הכרת", "פנים", "פרצוף", "פנים", "עם", "החוטם", "תני", "עד", "החוטם", "תא", "שמע", "אין", "מעידים", "אלא", "על", "פרצוף", "פנים", "עם", "החוטם", "תני", "עד", "החוטם"]

abbrev recognition := (words.drop 9).take 7
abbrev testimony := words.drop 22

theorem textualCase  :
    ((words.drop 5).take 4 = ["ואיזו", "היא", "הכרת", "פנים"] ∧
     (words.drop 9).take 7 = ["פרצוף", "פנים", "עם", "החוטם", "תני", "עד", "החוטם"]) ∧
    (recognition.take 7 = ["פרצוף","פנים","עם","החוטם","תני","עד","החוטם"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 11 = ["אין", "מעידים", "אלא", "על", "פרצוף", "פנים", "עם", "החוטם", "תני", "עד", "החוטם"]) ∧
    (testimony = recognition.take 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RepeatedCorrectionOfTheNosePhrase
