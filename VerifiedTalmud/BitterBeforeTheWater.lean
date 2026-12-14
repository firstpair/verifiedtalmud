import VerifiedTalmud.Catalog
/-! 20a:3–4. A true flag reads the refusal as an admission of defilement. The question is left unresolved in the text. The first flag records that something bitter was put in beforehand, the second that bitterness arises only afterwards. -/
namespace Talmud.BitterBeforeTheWater
open Catalog

def paragraph3 : List String := ["איבעיא", "להו", "אמרה", "איני", "שותה", "מחמת", "בריותא", "וחזרה", "ואמרה", "שותה", "אני", "מהו", "כיון", "דאמרה", "איני", "שותה", "טמאה", "אני", "קאמרה", "וכיון", "דאחזיק", "נפשה", "בטומאה", "לא", "מציא", "הדרה", "בה", "או", "דילמא", "כיון", "דאמרה", "שותה", "אני", "גליא", "דעתה", "דמחמת", "ביעתותא", "הוא", "דאמרה", "תיקו"]
def paragraph4 : List String := ["אמר", "אבוה", "דשמואל", "צריך", "שיתן", "מר", "לתוך", "המים", "מ\"ט", "דאמר", "קרא", "מי", "המרים", "שמרים", "כבר"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayRetract (confession : Bool) := !confession
abbrev fitWater (bitterFirst bitterLater : Bool) := bitterFirst

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 41).take 2 = ["אבוה", "דשמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 3).take 9 = ["איני", "שותה", "מחמת", "בריותא", "וחזרה", "ואמרה", "שותה", "אני", "מהו"]) ∧
    (mayRetract c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b l : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 43).take 5 = ["צריך", "שיתן", "מר", "לתוך", "המים"]) ∧
    (fitWater b l = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> decide

end Talmud.BitterBeforeTheWater
