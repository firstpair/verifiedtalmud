import VerifiedTalmud.Catalog
/-! 74b:2. Model Rava’s reading of this winepress clause alone. The rejected reading also counts treading alone as sufficient. -/
namespace Talmud.PitchAndTreadingInTheWinepress
open Catalog

def words : List String := ["גמ׳", "אמר", "רבא", "דוקא", "זפתה", "אבל", "דרך", "בה", "לא", "פשיטא", "זפתה", "תנן", "מהו", "דתימא", "הוא", "הדין", "אפילו", "דרך", "בה", "והאי", "דקתני", "זפתה", "אורחא", "דמלתא", "קתני", "קמ\"ל"]

abbrev cleanse (broad pitch trod : Bool) := pitch || (broad && trod)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 8 = ["אמר", "רבא", "דוקא", "זפתה", "אבל", "דרך", "בה", "לא"]) ∧
    (cleanse false p true = cleanse false p false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 7 = ["מהו", "דתימא", "הוא", "הדין", "אפילו", "דרך", "בה"] ∧
     (words.drop 22).take 4 = ["אורחא", "דמלתא", "קתני", "קמ\"ל"]) ∧
    (cleanse true p t ≠ cleanse false p t ↔ p = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

end Talmud.PitchAndTreadingInTheWinepress
