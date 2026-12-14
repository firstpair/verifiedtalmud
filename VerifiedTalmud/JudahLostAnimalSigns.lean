import VerifiedTalmud.Catalog
/-! 30b:17. Restrict to Rav Yehuda’s examples. Running means running among vines and overturned describes the donkey’s equipment. The alternative is ordinary grazing on the road. Use a pair of observations, one for each animal. Both signs must be absent for both cases to be exempt. -/
namespace Talmud.JudahLostAnimalSigns
open Catalog

def words : List String := ["גמ׳", "אטו", "כל", "הני", "דאמרינן", "לאו", "אבידה", "הוו", "אמר", "רב", "יהודה", "הכי", "קאמר", "אי", "זו", "היא", "כלל", "אבידה", "שהוא", "חייב", "בה", "מצא", "חמור", "ופרה", "רועין", "בדרך", "אין", "זו", "אבידה", "ולא", "מיחייב", "בה", "חמור", "וכליו", "הפוכים", "פרה", "ורצה", "בין", "הכרמים", "הרי", "זו", "אבידה", "ומיחייב", "בה"]

abbrev duty (cow running overturned : Bool) := if cow then running else overturned

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 1 = ["יהודה"]) else
  false

theorem textualCase (r o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 32).take 7 = ["חמור", "וכליו", "הפוכים", "פרה", "ורצה", "בין", "הכרמים"] ∧
     (words.drop 39).take 5 = ["הרי", "זו", "אבידה", "ומיחייב", "בה"]) ∧
    (duty true r o ≠ duty false r o ↔ r ≠ o) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

theorem consequence (r o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 21).take 8 = ["מצא", "חמור", "ופרה", "רועין", "בדרך", "אין", "זו", "אבידה"]) ∧
    ((duty true r o = false ∧ duty false r o = false) ↔ r = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

end Talmud.JudahLostAnimalSigns
