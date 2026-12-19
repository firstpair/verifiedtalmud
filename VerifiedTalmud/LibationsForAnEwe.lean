import VerifiedTalmud.Catalog
/-! 92a:1. Rav Pappa answers from the Temple token. For sheep, being female keeps both a young and a mature animal in the ordinary category. The token stands for the libation amount. With only sheep in the comparison, the exception for rams removes mature males, without removing males as a class. -/
namespace Talmud.LibationsForAnEwe
open Catalog

def words : List String := ["נסכי", "רחלה", "בכמה", "ופשטינא", "ליה", "ממתניתין", "גדי", "משמש", "נסכי", "צאן", "של", "גדולים", "ושל", "קטנים", "של", "זכרים", "ושל", "נקבות", "חוץ", "משל", "אילים:"]

def context91bp24 : List String := ["אמר", "רב", "פפא", "בדיק", "לן", "רבא"]
def kidToken (mature male : Bool) := !(mature && male)
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context91bp24.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rava» then decide ((context91bp24.drop 3).take 3 = ["בדיק", "לן", "רבא"]) else
  false

theorem textualCase (age : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["נסכי", "רחלה", "בכמה"]) ∧
    (kidToken age false = kidToken false true) := by
  refine ⟨by decide, ?_⟩
  cases age <;> decide

theorem consequence (mature male : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 7 = ["של", "זכרים", "ושל", "נקבות", "חוץ", "משל", "אילים:"]) ∧
    (kidToken mature male = false ↔ mature = true ∧ male = true) := by
  refine ⟨by decide, ?_⟩
  cases mature <;> cases male <;> decide

end Talmud.LibationsForAnEwe
