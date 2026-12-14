import VerifiedTalmud.Catalog
/-! 9b:5. The flags record actual removal of the bread and arrival of its time. The bracketed word in the baraita is not used as a witness. Burning depends on the removal stage being reached before the loaf broke. -/
namespace Talmud.ShewbreadRemovalTime
open Catalog

def words : List String := ["איתיביה", "ר'", "יוחנן", "לריש", "לקיש", "עד", "שלא", "פרקה", "נפרס", "[לחמה]", "הלחם", "פסול", "ואין", "מקטיר", "עליו", "את", "הבזיכין", "ואם", "משפרקה", "נפרס", "לחמה", "הלחם", "פסול", "ומקטיר", "עליו", "את", "הבזיכין", "ואמר", "רבי", "אלעזר", "לא", "פרקה", "ממש", "אלא", "כיון", "שהגיע", "זמנה", "לפרק", "ואע\"פ", "שלא", "פירקה"]

abbrev removed (actual timeArrived : Bool) := actual || timeArrived

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 2 = ["לריש", "לקיש"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 27).take 3 = ["ואמר", "רבי", "אלעזר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 33).take 5 = ["אלא", "כיון", "שהגיע", "זמנה", "לפרק"]) ∧
    (removed false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 17).take 10 = ["ואם", "משפרקה", "נפרס", "לחמה", "הלחם", "פסול", "ומקטיר", "עליו", "את", "הבזיכין"]) ∧
    (removed a t = false ↔ a = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

end Talmud.ShewbreadRemovalTime
