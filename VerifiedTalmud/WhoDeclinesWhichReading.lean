import VerifiedTalmud.Catalog
/-! 3b:11–12. Two decline the explanations of three others. Ravina and Rabba bar Ulla are not linked: the first name has two bearers and the second has no catalog entry. The flag marks the passage that deals with sacred food. -/
namespace Talmud.WhoDeclinesWhichReading
open Catalog

def paragraph11 : List String := ["רבינא", "ורבה", "בר", "עולא", "כאביי", "ורבא", "ורב", "אשי", "לא", "אמרי", "משום", "דקשיא", "להו", "וכולן"]
def paragraph12 : List String := ["כולהו", "כרבה", "בר", "עולא", "לא", "אמרי", "להך", "לישנא", "דאמרת", "הכא", "עיקר", "אדרבה", "התם", "עיקר", "דבקדשים", "קאי"]

def words : List String := paragraph11 ++ paragraph12
abbrev primary (dealsWithSacred : Bool) := dealsWithSacred

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 1 = ["כאביי"]) else
  if p = «rava» then decide ((words.drop 5).take 1 = ["ורבא"]) else
  if p = «rav-ashi» then decide ((words.drop 6).take 2 = ["ורב", "אשי"]) else
  false

theorem textualCase (declining declined : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 6 = ["כאביי", "ורבא", "ורב", "אשי", "לא", "אמרי"]) ∧
    (declining = 2 → declined = 3 → declining + declined = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 25).take 5 = ["אדרבה", "התם", "עיקר", "דבקדשים", "קאי"]) ∧
    (primary s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhoDeclinesWhichReading
