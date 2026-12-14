import VerifiedTalmud.Catalog
/-! 69b:15–16. The flags record that she is rumored to have been with her betrothed and with others. Abaye’s Rav holds that if she gave herself to the betrothed she gave herself to all. In the second version Rav and Shmuel differ (mamzer or of unknown father); Rava limits Rav to a woman rumored with others but not with the betrothed. -/
namespace Talmud.BetrothedWhoConceived
open Catalog

def paragraph15 : List String := ["א\"ל", "אביי", "לעולם", "אימא", "לך", "כל", "היכא", "דדיימא", "מיניה", "אע\"ג", "דלא", "דיימא", "מעלמא", "אמר", "רב", "הולד", "ממזר", "מ\"ט", "דאמרינן", "מדאפקרא", "נפשה", "לגבי", "ארוס", "אפקרא", "נפשה", "לעלמא", "ומתני'", "שהיו", "שניהם", "חבושים", "בבית", "האסורין"]
def paragraph16 : List String := ["איכא", "דאמרי", "בבא", "עליה", "כ\"ע", "לא", "פליגי", "דבתריה", "דידיה", "שדינן", "ליה", "והכי", "איתמר", "ארוסה", "שעיברה", "רב", "אמר", "הולד", "ממזר", "ושמואל", "אמר", "הולד", "שתוקי", "אמר", "רבא", "מסתברא", "מילתיה", "דרב", "דלא", "דיימא", "מיניה", "ודיימא", "מעלמא"]

def words : List String := paragraph15 ++ paragraph16
abbrev abayeRav (withHim withOthers : Bool) : Bool := withHim || withOthers
abbrev ravaRav (withHim withOthers : Bool) : Bool := !withHim && withOthers

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 3 = ["אביי", "לעולם", "אימא"]) else
  if p = «rav» then decide ((words.drop 13).take 4 = ["אמר", "רב", "הולד", "ממזר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 51).take 4 = ["ושמואל", "אמר", "הולד", "שתוקי"]) else
  if p = «rava» then decide ((words.drop 55).take 3 = ["אמר", "רבא", "מסתברא"]) else
  false

theorem textualCase (h o : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 7 = ["מדאפקרא", "נפשה", "לגבי", "ארוס", "אפקרא", "נפשה", "לעלמא"]) ∧
    (abayeRav true o = true ∧ (abayeRav h o = false ↔ h = false ∧ o = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

theorem consequence (h o : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 57).take 8 = ["מסתברא", "מילתיה", "דרב", "דלא", "דיימא", "מיניה", "ודיימא", "מעלמא"]) ∧
    (ravaRav h o = true ↔ h = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

end Talmud.BetrothedWhoConceived
