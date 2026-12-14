import VerifiedTalmud.Catalog
/-! 16a:9–10. A true flag means their own impurity and a false flag imparting impurity to others. The flag marks a fourth-degree item in sacred food, which is not called impure, whereas the verse here uses that word. -/
namespace Talmud.LiquidsSelfImpurity
open Catalog

def paragraph9 : List String := ["א\"ל", "רב", "הונא", "בר", "חיננא", "לבריה", "כי", "עיילת", "לקמיה", "דרב", "פפא", "רמי", "ליה", "מי", "אמר", "שמואל", "דכן", "מלטמא", "טומאת", "אחרים", "אבל", "טומאת", "עצמן", "יש", "להן", "קרי", "כאן", "(ויקרא", "ז,", "יט)", "והבשר", "אשר", "יגע", "בכל", "טמא", "לא", "יאכל"]
def paragraph10 : List String := ["אמר", "רב", "שישא", "ברי'", "דרב", "אידי", "מידי", "דהוה", "ארביעי", "בקדש", "מתקיף", "לה", "רב", "אשי", "רביעי", "בקדש", "לא", "איקרי", "טמא", "האי", "איקרי", "טמא", "קשיא"]

def words : List String := paragraph9 ++ paragraph10
abbrev impureFor (self : Bool) := self
abbrev calledImpure (fourth : Bool) := !fourth

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chinana» then decide ((words.drop 2).take 3 = ["הונא", "בר", "חיננא"]) else
  if p = «rav-pappa» then decide ((words.drop 9).take 2 = ["דרב", "פפא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 1 = ["שמואל"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 39).take 1 = ["שישא"]) else
  if p = «rav-ashi» then decide ((words.drop 50).take 1 = ["אשי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 16).take 9 = ["דכן", "מלטמא", "טומאת", "אחרים", "אבל", "טומאת", "עצמן", "יש", "להן"]) ∧
    (impureFor s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 51).take 8 = ["רביעי", "בקדש", "לא", "איקרי", "טמא", "האי", "איקרי", "טמא"]) ∧
    (calledImpure f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LiquidsSelfImpurity
