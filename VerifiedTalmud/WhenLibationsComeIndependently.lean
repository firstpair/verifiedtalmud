import VerifiedTalmud.Catalog
/-! 44b:8–9. Accompanied means that the meal offering and libations come with the sacrifice. The Rabbis extend the accompanying order. Rabbi gives the independent libations priority because of song. -/
namespace Talmud.WhenLibationsComeIndependently
open Catalog

def paragraph8 : List String := ["אלא", "בבאים", "עם", "הזבח", "דכ\"ע", "לא", "פליגי", "דמנחה", "ואחר", "כך", "נסכים", "דהכתיב", "עולה", "ומנחה", "כי", "פליגי", "בבאין", "בפני", "עצמן", "רבנן", "סברי", "מדבאין", "עם", "הזבח", "מנחה", "ואחר", "כך", "נסכים", "בפני", "עצמן", "נמי", "מנחה", "ואחר", "כך", "נסכים"]
def paragraph9 : List String := ["ורבי", "התם", "הוא", "דאיידי", "דאתחיל", "באכילה", "גמר", "לה", "לכולא", "מילתא", "דאכילה", "אבל", "בפני", "עצמן", "נסכים", "עדיפי", "הואיל", "דמיתאמרא", "שירה", "עלייהו:"]

def words : List String := paragraph8 ++ paragraph9
abbrev mealFirst (nasi accompanied : Bool) := accompanied || !nasi

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 35).take 1 = ["ורבי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 10 = ["בבאים", "עם", "הזבח", "דכ\"ע", "לא", "פליגי", "דמנחה", "ואחר", "כך", "נסכים"]) ∧
    (mealFirst n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 28).take 7 = ["בפני", "עצמן", "נמי", "מנחה", "ואחר", "כך", "נסכים"] ∧
     (words.drop 46).take 9 = ["אבל", "בפני", "עצמן", "נסכים", "עדיפי", "הואיל", "דמיתאמרא", "שירה", "עלייהו:"]) ∧
    (mealFirst true a ≠ mealFirst false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WhenLibationsComeIndependently
