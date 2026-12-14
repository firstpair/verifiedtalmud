import VerifiedTalmud.Catalog
/-! 39b:16. Code the origin of the instrument and of the thing harmed by one flag each. The verse about Moab is the occasion and the nation is not modeled as a person. Both sayings concern damage from inside. They apply exactly when the two origins coincide. -/
namespace Talmud.AxeHandleProverb
open Catalog

def words : List String := ["(שמואל", "ב", "ח,", "ב)", "ויך", "את", "מואב", "וימדדם", "בחבל", "השכב", "אותם", "ארצה", "אמר", "רבי", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי", "היינו", "דאמרי", "אינשי", "מיניה", "וביה", "אבא", "ליזיל", "ביה", "נרגא", "כי", "אתא", "רב", "דימי", "אמר", "ירך", "מתוכה", "מסרחת"]

abbrev fromWithin (source target : Bool) := source == target

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 17).take 3 = ["שמעון", "בן", "יוחי"]) else
  if p = «rav-dimi» then decide ((words.drop 32).take 1 = ["דימי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 23).take 6 = ["מיניה", "וביה", "אבא", "ליזיל", "ביה", "נרגא"]) ∧
    (fromWithin a a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 34).take 3 = ["ירך", "מתוכה", "מסרחת"]) ∧
    (fromWithin a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AxeHandleProverb
