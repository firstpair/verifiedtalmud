import VerifiedTalmud.Catalog
/-! 55a:9–10. Number the days. Abaye defers the second and Rava the seventh. A true flag selects Rava’s answer, which the teaching supports; a false flag selects Abaye’s. -/
namespace Talmud.WhichPsalmIsDeferred
open Catalog

def paragraph9 : List String := ["ואנן", "דאית", "לן", "תרי", "יומי", "היכי", "עבדינן", "אביי", "אמר", "שני", "ידחה"]
def paragraph10 : List String := ["רבא", "אמר", "שביעי", "ידחה", "תניא", "כותיה", "דרבא", "אם", "חל", "שבת", "להיות", "באחד", "מהן", "ימוטו", "ידחה"]

def words : List String := paragraph9 ++ paragraph10
abbrev deferredDay (followsRava : Bool) : Nat := if followsRava then 7 else 2

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 7).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 11).take 1 = ["רבא"]) else
  false

theorem textualCase (a r : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["אביי", "אמר", "שני", "ידחה"]) ∧
    (a = 2 → r = 7 → r - a = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 3 = ["תניא", "כותיה", "דרבא"]) ∧
    (deferredDay r = 7 ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WhichPsalmIsDeferred
