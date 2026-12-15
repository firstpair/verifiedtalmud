import VerifiedTalmud.Catalog
/-! 173a:21–22. First flag: the deed is ambiguous (“my field”); second: the holder of the deed bears the ambiguity. Ravina asks whether the larger field would then be sold, as it would if the holder did not bear it. First flag: the party is the holder of the document; second: its wording is ambiguous. The holder is at a disadvantage, so he gets the lesser reading. Ravina is taken as ravina-(i), Rava’s disciple. -/
namespace Talmud.MyFieldIsSoldToYou
open Catalog

def paragraph21 : List String := ["אמר", "ליה", "רבינא", "לרבא", "אלא", "מעתה", "שדי", "מכורה", "לך", "שדה", "גדולה", "מכורה", "לו", "שדה", "שיש", "לי", "מכורה", "לך", "כל", "שדותיו", "מכורין", "לו"]
def paragraph22 : List String := ["התם", "יד", "בעל", "השטר", "על", "התחתונה:"]

def words : List String := paragraph21 ++ paragraph22
abbrev soldLarger (ambiguous holderBears : Bool) : Bool := ambiguous && !holderBears
abbrev holderLoses (isHolder ambiguous : Bool) : Bool := isHolder && ambiguous

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 4 = ["שדה", "גדולה", "מכורה", "לו"]) ∧
    (soldLarger true false = true ∧ soldLarger a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (h a : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 6 = ["התם", "יד", "בעל", "השטר", "על", "התחתונה:"]) ∧
    (holderLoses true true = true ∧ holderLoses false a = false ∧ holderLoses h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

end Talmud.MyFieldIsSoldToYou
