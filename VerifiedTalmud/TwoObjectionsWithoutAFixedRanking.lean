import VerifiedTalmud.Catalog
/-! 15b:12. For Rav Yosef’s proposed transfer from heavenly ostracism, a possible lighter regime blocks transfer of a permission and a possible stricter regime blocks transfer of a prohibition. Model these as objections, without deciding either ranking. The text attributes uncertainty to him. Each argument can face a different possible countermodel even though one fixed ranking cannot support both objections. -/
namespace Talmud.TwoObjectionsWithoutAFixedRanking
open Catalog

def words : List String := ["קיל", "והא", "אמרת", "חמיר", "ספוקי", "מספקא", "ליה", "זיל", "הכא", "קמדחי", "ליה", "וזיל", "הכא", "קמדחי", "ליה"]

def context15bp11 : List String := ["מנודה", "מהו", "בתשמיש", "המטה", "אמר", "רב", "יוסף", "ת\"ש", "כל", "אותן", "שנים", "שהיו", "ישראל", "במדבר", "מנודין", "היו", "ושימשו", "מטותיהן", "א\"ל", "אביי", "ודלמא", "מנודה", "לשמים", "שאני", "דקיל"]
inductive Order where
  | lighter | equal | harder
  deriving DecidableEq
def disproves (permission : Bool) (rank : Order) :=
  if permission then rank == .lighter else rank == .harder
def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context15bp11.drop 4).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((context15bp11.drop 18).take 2 = ["א\"ל", "אביי"]) else
  false

theorem textualCase (rank : Order) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["קיל", "והא", "אמרת", "חמיר"]) ∧
    (((context15bp11.drop 20).take 5 = ["ודלמא", "מנודה", "לשמים", "שאני", "דקיל"]) ∧ (¬ (disproves true rank = true ∧ disproves false rank = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases rank <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 3 = ["ספוקי", "מספקא", "ליה"] ∧
     (words.drop 7).take 8 = ["זיל", "הכא", "קמדחי", "ליה", "וזיל", "הכא", "קמדחי", "ליה"]) ∧
    (((context15bp11.drop 20).take 5 = ["ודלמא", "מנודה", "לשמים", "שאני", "דקיל"]) ∧ (∀ p, ∃ r, disproves p r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro p
  cases p
  · exact ⟨.harder, rfl⟩
  · exact ⟨.lighter, rfl⟩

end Talmud.TwoObjectionsWithoutAFixedRanking
