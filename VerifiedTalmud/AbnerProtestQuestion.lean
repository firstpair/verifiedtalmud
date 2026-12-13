import VerifiedTalmud.Catalog
/-! 20a:10. Rav Yehuda reports Rav’s view that Abner failed to protest to Saul. Rabbi Yitzḥak says his protest went unheeded. Lack of an effective protest alone cannot decide whether he spoke. If Abner did speak, an ineffective protest isolates the failure to heed it. With no protest, whether it would have been heeded cannot be inferred from this outcome. -/
namespace Talmud.AbnerProtestQuestion
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "מפני", "מה", "נענש", "אבנר", "מפני", "שהיה", "לו", "למחות", "בשאול", "ולא", "מיחה", "ר'", "יצחק", "אמר", "מיחה", "ולא", "נענה", "ושניהן", "מקרא", "אחד", "דרשו", "(שמואל", "ב", "ג,", "לג)", "ויקונן", "המלך", "אל", "אבנר", "ויאמר", "הכמות", "נבל", "ימות", "אבנר", "ידיך", "לא", "אסורות", "ורגליך", "לא", "לנחשתים", "הוגשו"]

def heard (objected heeded : Bool) := objected && heeded

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 4).take 2 = ["רב", "מפני"]) else
  if p = «abner» then decide ((words.drop 8).take 1 = ["אבנר"]) else
  if p = «king-saul» then decide ((words.drop 13).take 1 = ["בשאול"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 17).take 2 = ["יצחק", "אמר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «abner» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 9).take 7 = ["מפני", "שהיה", "לו", "למחות", "בשאול", "ולא", "מיחה"] ∧
     (words.drop 19).take 3 = ["מיחה", "ולא", "נענה"]) ∧
    (heard false h = heard true false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (o h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «abner» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 22).take 4 = ["ושניהן", "מקרא", "אחד", "דרשו"] ∧
     (words.drop 30).take 4 = ["ויקונן", "המלך", "אל", "אבנר"]) ∧
    ((heard o h = false ∧ o = true) ↔ o = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases h <;> decide

end Talmud.AbnerProtestQuestion
