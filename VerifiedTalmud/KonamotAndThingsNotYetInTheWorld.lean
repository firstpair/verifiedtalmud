import VerifiedTalmud.Catalog
/-! 59a:10. The first flag says the vow is a konam, the second that the object already exists. Since a person may forbid another’s produce to himself, a konam can also apply to a thing not yet in the world. Only konamot are different; an ordinary consecration of something not yet in existence does not take effect, while anything already existing can be consecrated or forbidden. -/
namespace Talmud.KonamotAndThingsNotYetInTheWorld
open Catalog

def words : List String := ["אלא", "אמר", "רב", "יוסף", "קונמות", "קאמרת", "שאני", "קונמות", "מתוך", "שאדם", "אוסר", "פירות", "חבירו", "עליו", "אדם", "מקדיש", "דבר", "שלא", "בא", "לעולם"]

abbrev takesEffect (konam existsNow : Bool) : Bool := konam || existsNow

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 4 = ["קונמות", "קאמרת", "שאני", "קונמות"]) ∧
    (takesEffect true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 14).take 6 = ["אדם", "מקדיש", "דבר", "שלא", "בא", "לעולם"]) ∧
    (takesEffect false false = false ∧ takesEffect k true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.KonamotAndThingsNotYetInTheWorld
