import VerifiedTalmud.Catalog
/-! 102a:8. The teaching Rav Yosef cites in answer to Rabbi Zeira differentiates a displaced bolt from one recessed in the ground. Rabbi Yehuda’s stricter restriction matters precisely for the latter without displacement. Under the two reported tests displacement is necessary and sufficient for both positions to prohibit. -/
namespace Talmud.ZeiraLatchDistinctions
open Catalog

def words : List String := ["בעי", "רבי", "זירא", "נקמז", "מהו", "אמר", "רב", "יוסף", "מאי", "תיבעי", "ליה", "לא", "שמיע", "ליה", "הא", "דתניא", "נשמט", "אסור", "נקמז", "מותר", "ורבי", "יהודה", "אמר", "נקמז", "אף", "על", "פי", "שאינו", "נשמט", "אסור"]

def blocked (strict loose sunk : Bool) := loose || (strict && sunk)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["רבי", "זירא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 1 = ["יהודה"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 14 = ["נשמט", "אסור", "נקמז", "מותר", "ורבי", "יהודה", "אמר", "נקמז", "אף", "על", "פי", "שאינו", "נשמט", "אסור"]) ∧
    (blocked true l s ≠ blocked false l s ↔ l = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (l s : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 4 = ["נשמט", "אסור", "נקמז", "מותר"] ∧
     (words.drop 24).take 6 = ["אף", "על", "פי", "שאינו", "נשמט", "אסור"]) ∧
    ((blocked true l s = true ∧ blocked false l s = true) ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.ZeiraLatchDistinctions
