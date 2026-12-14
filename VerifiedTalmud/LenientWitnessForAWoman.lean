import VerifiedTalmud.Catalog
/-! 25b:3. The first flag marks testimony that frees a woman to remarry, the second Rabbi Yehuda’s view. Rav Yosef accepts the witness because the Rabbis were lenient with testimony for a woman. Rav Menashe holds with Rabbi Yehuda, so he accepts the witness in any case. -/
namespace Talmud.LenientWitnessForAWoman
open Catalog

def words : List String := ["לימא", "רב", "יוסף", "דאמר", "כרבי", "יהודה", "אמר", "לך", "רב", "יוסף", "אנא", "דאמרי", "אפי'", "לרבנן", "ושאני", "עדות", "אשה", "דאקילו", "בה", "רבנן", "ורב", "מנשה", "דאמר", "כרבי", "יהודה:"]

abbrev acceptsWitness (forWoman yehudaView : Bool) : Bool := forWoman || yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["לימא", "רב", "יוסף"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 4 = ["דאמר", "כרבי", "יהודה", "אמר"]) else
  if p = «rav-menashe» then decide ((words.drop 20).take 3 = ["ורב", "מנשה", "דאמר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-menashe» = true ∧
     (words.drop 15).take 5 = ["עדות", "אשה", "דאקילו", "בה", "רבנן"]) ∧
    (acceptsWitness true y = true ∧ (acceptsWitness false y = true ↔ y = true)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (f y : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-menashe» = true ∧
     (words.drop 20).take 4 = ["ורב", "מנשה", "דאמר", "כרבי"]) ∧
    (acceptsWitness f true = true ∧ (acceptsWitness f y = false ↔ f = false ∧ y = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases y <;> decide

end Talmud.LenientWitnessForAWoman
