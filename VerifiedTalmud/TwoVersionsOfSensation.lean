import VerifiedTalmud.Catalog
/-! 43a:10–12. The flag marks sensation through the whole body. The first version follows the sensation, the second the manner of exit. -/
namespace Talmud.TwoVersionsOfSensation
open Catalog

def paragraph10 : List String := ["אמר", "שמואל", "כל", "שכבת", "זרע", "שאין", "כל", "גופו", "מרגיש", "בה", "אינה", "מטמאה", "מ\"ט", "שכבת", "זרע", "אמר", "רחמנא", "בראויה", "להזריע"]
def paragraph11 : List String := ["מיתיבי", "היה", "מהרהר", "בלילה", "ועמד", "ומצא", "בשרו", "חם", "טמא", "תרגמא", "רב", "הונא", "במשמש", "מטתו", "בחלומו", "דאי", "אפשר", "לשמש", "בלא", "הרגשה"]
def paragraph12 : List String := ["לישנא", "אחרינא", "אמר", "שמואל", "כל", "שכבת", "זרע", "שאינו", "יורה", "כחץ", "אינה", "מטמאה", "מאי", "איכא", "בין", "האי", "לישנא", "להאי", "לישנא", "איכא", "בינייהו", "נעקרה", "בהרגשה", "ויצאה", "שלא", "בהרגשה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev firstVersion (felt : Bool) := felt
abbrev secondVersion (shoots : Bool) := shoots

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-huna» then decide ((words.drop 29).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 5).take 7 = ["שאין", "כל", "גופו", "מרגיש", "בה", "אינה", "מטמאה"]) ∧
    (firstVersion f = false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 60).take 5 = ["נעקרה", "בהרגשה", "ויצאה", "שלא", "בהרגשה"]) ∧
    (f = true → s = false → firstVersion f ≠ secondVersion s) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.TwoVersionsOfSensation
