import VerifiedTalmud.Catalog
/-! 8b:23. The challenge applies both conclusions to the same pre-sunrise recitation. Identifying time classification and obligation makes them incompatible. Separate the description of the time from the duty fulfilled. This consistency witness does not establish a practical time boundary. -/
namespace Talmud.DaytimeDescriptionAndTheNightObligation
open Catalog

def words : List String := ["הא", "גופא", "קשיא", "אמרת", "פעמים", "שאדם", "קורא", "קרית", "שמע", "שתי", "פעמים", "ביום", "אלמא", "קודם", "הנץ", "החמה", "יממא", "הוא", "והדר", "תני", "יוצא", "בהן", "ידי", "חובתו", "אחת", "של", "יום", "ואחת", "של", "לילה", "אלמא", "ליליא", "הוא"]

abbrev readings77 (clockDay dutyDay : Bool) := clockDay = true ∧ dutyDay = false

theorem textualCase (d : Bool) :
    ((words.drop 9).take 9 = ["שתי", "פעמים", "ביום", "אלמא", "קודם", "הנץ", "החמה", "יממא", "הוא"] ∧
     (words.drop 24).take 9 = ["אחת", "של", "יום", "ואחת", "של", "לילה", "אלמא", "ליליא", "הוא"]) ∧
    (¬ readings77 d d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    ((words.drop 0).take 3 = ["הא", "גופא", "קשיא"] ∧
     (words.drop 24).take 6 = ["אחת", "של", "יום", "ואחת", "של", "לילה"]) ∧
    (readings77 true false ∧ ¬ readings77 false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DaytimeDescriptionAndTheNightObligation
