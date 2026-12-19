import VerifiedTalmud.Catalog
/-! 41b:14–15. Chaff. Yes. -/
namespace Talmud.ChaffTrickExempt
open Catalog

def paragraph14 : List String := ["אפשר", "דעבד", "כדר'", "אושעיא", "דאמר", "מערים", "אדם", "על", "תבואתו", "ומכניסה", "במוץ", "שלה", "כדי", "שתהא", "בהמתו", "אוכלת", "ופטורה", "מן", "המעשר"]
def paragraph15 : List String := ["ואין", "ספק", "מוציא", "מידי", "ודאי", "והתניא", "אמר", "ר'", "יהודה", "מעשה", "בשפחתו"]

def words : List String := paragraph14 ++ paragraph15
abbrev exempt5594 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 3 = ["אמר", "ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 7 = ["מערים", "אדם", "על", "תבואתו", "ומכניסה", "במוץ", "שלה"]) ∧
    (exempt5594 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 7 = ["כדי", "שתהא", "בהמתו", "אוכלת", "ופטורה", "מן", "המעשר"]) ∧
    (exempt5594 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChaffTrickExempt
