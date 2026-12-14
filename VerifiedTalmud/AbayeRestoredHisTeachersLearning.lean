import VerifiedTalmud.Catalog
/-! 41a:4. The flags mark that he had learned, that he forgot in his illness, and that Abaye reviewed it before him. Forgotten learning is regained only by being restored. Abaye reports what he learned back to its source: you told it to us. -/
namespace Talmud.AbayeRestoredHisTeachersLearning
open Catalog

def words : List String := ["רב", "יוסף", "חלש", "איעקר", "ליה", "למודיה", "אהדריה", "אביי", "קמיה", "היינו", "דבכל", "דוכתא", "אמרינן", "אמר", "רב", "יוסף", "לא", "שמיע", "לי", "הדא", "שמעתא", "אמר", "ליה", "אביי", "את", "אמריתה", "ניהלן", "ומהא", "מתניתא", "אמריתה", "ניהלן"]

abbrev knows (learned forgotten restored : Bool) : Bool := learned && (!forgotten || restored)
abbrev sourceOf (teller : Person) : Person := if teller = «abaye» then «rav-yosef-b-chiyya» else teller

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["רב", "יוסף", "חלש"]) else
  if p = «abaye» then decide ((words.drop 6).take 3 = ["אהדריה", "אביי", "קמיה"]) else
  false

theorem textualCase (l f r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 6 = ["איעקר", "ליה", "למודיה", "אהדריה", "אביי", "קמיה"]) ∧
    (knows true true true = true ∧ knows true true false = false ∧ (knows l f r = true → l = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> cases r <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 5 = ["את", "אמריתה", "ניהלן", "ומהא", "מתניתא"]) ∧
    (sourceOf «abaye» = «rav-yosef-b-chiyya») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeRestoredHisTeachersLearning
