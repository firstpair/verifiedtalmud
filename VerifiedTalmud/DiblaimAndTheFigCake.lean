import VerifiedTalmud.Catalog
/-! 87b:1. The first flag marks the mother as of ill repute and the second the daughter. The name is read as dibba, ill repute: she was of ill repute and the daughter of one. Both read the name from devela, a cake of pressed figs. The first flag marks Shmuel’s reading, that she was sweet to all; the second Rabbi Yoḥanan’s, that all trod upon her. Either reading derives the name from the fig cake. -/
namespace Talmud.DiblaimAndTheFigCake
open Catalog

def words : List String := ["דבלים", "דבה", "רעה", "בת", "דבה", "רעה", "ושמואל", "אמר", "שמתוקה", "בפי", "הכל", "כדבלה", "ורבי", "יוחנן", "אמר", "שהכל", "דשין", "בה", "כדבלה"]

abbrev illRepute (mother daughter : Bool) := mother && daughter
abbrev figReading (sweet trodden : Bool) := sweet || trodden

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 2 = ["ושמואל", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  false

theorem textualCase (m d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["דבלים", "דבה", "רעה", "בת", "דבה", "רעה"]) ∧
    (illRepute m d = true ↔ m = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

theorem consequence (s t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 4 = ["שמתוקה", "בפי", "הכל", "כדבלה"]) ∧
    (figReading true t = true ∧ figReading s true = true ∧ figReading false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.DiblaimAndTheFigCake
