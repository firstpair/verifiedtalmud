import VerifiedTalmud.Catalog
/-! 55b:7–8. The number is the animal’s age in years. A sin offering must be within its first year, and one past its year is uncommon, so a female in its second year is presumed a peace offering. Fates: 0 offered as a peace offering, 1 left in a chamber to die. Ḥananya ben Ḥakhinai says a goat in its first year is “for a sin offering”; Abaye explains it as being treated like a sin offering and left to die. The catalog’s Rabbi Ḥananya ben Ḥakhinai is meant. -/
namespace Talmud.FemaleFoundInItsFirstYear
open Catalog

def paragraph7 : List String := ["ודילמא", "חטאת", "היא", "חטאת", "בת", "שנתה", "ואישתכח", "בת", "שתי", "שנים", "ודילמא", "חטאת", "שעברה", "שנתה", "לא", "שכיח"]
def paragraph8 : List String := ["אשתכח", "בת", "שנתה", "מאי", "תניא", "חנניא", "בן", "חכינאי", "אומר", "עז", "בת", "שנתה", "לחטאת", "לחטאת", "סלקא", "דעתך", "אלא", "אמר", "אביי", "כחטאת", "כונסה", "לכיפה", "והיא", "מתה", "מאליה"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayBeSinOffering (ageYears : Nat) : Bool := decide (ageYears ≤ 1)
abbrev fate (firstYear : Bool) : Nat := if firstYear then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hananyah-b-hakhinai» then decide ((words.drop 21).take 3 = ["חנניא", "בן", "חכינאי"]) else
  if p = «abaye» then decide ((words.drop 34).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hananyah-b-hakhinai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 7 = ["חטאת", "בת", "שנתה", "ואישתכח", "בת", "שתי", "שנים"]) ∧
    (mayBeSinOffering 1 = true ∧ mayBeSinOffering 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hananyah-b-hakhinai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 32).take 9 = ["אלא", "אמר", "אביי", "כחטאת", "כונסה", "לכיפה", "והיא", "מתה", "מאליה"]) ∧
    (fate true = 1 ∧ fate false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FemaleFoundInItsFirstYear
