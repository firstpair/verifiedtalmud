import VerifiedTalmud.Catalog
/-! 44b:9. The flags mark an earthenware vessel and hard ground. Rav’s remark about the slopes of Babylonia is the reason cited. It is not modeled. -/
namespace Talmud.HardGroundCaution
open Catalog

def words : List String := ["אמר", "רב", "פפא", "לא", "ישתין", "אדם", "מים", "לא", "על", "כלי", "חרס", "ולא", "על", "מקום", "קשה", "דאמר", "רב", "הני", "מדורי", "דבבל", "מהדרי", "מיא", "לעין", "עיטם", "אמר", "אביי", "הא", "איתתא", "לא", "תקום", "להדיא", "באנפי", "ינוקא", "אגיסא", "לית", "לן", "בה"]

abbrev avoid (earthen hard : Bool) := earthen || hard

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  if p = «rav» then decide ((words.drop 15).take 2 = ["דאמר", "רב"]) else
  if p = «abaye» then decide ((words.drop 25).take 1 = ["אביי"]) else
  false

theorem textualCase (e h : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 8 = ["לא", "על", "כלי", "חרס", "ולא", "על", "מקום", "קשה"]) ∧
    (avoid e h = false ↔ e = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

theorem consequence (e h : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 17).take 7 = ["הני", "מדורי", "דבבל", "מהדרי", "מיא", "לעין", "עיטם"]) ∧
    (avoid true h = true ∧ avoid e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

end Talmud.HardGroundCaution
