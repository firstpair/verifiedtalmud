import VerifiedTalmud.Catalog
/-! 38b:4–7. The first flag selects Beit Hillel; the second marks a sin offering. Rava explains why the ruling counts as stringent for Beit Shammai. One placement permits and renders piggul for every offering. -/
namespace Talmud.OnePlacementOrTwoForTheSinOffering
open Catalog

def paragraph4 : List String := ["תניא", "רבי", "אליעזר", "בן", "יעקב", "אומר", "בית", "שמאי", "אומרים", "שתי", "מתנות", "שבחטאת", "ואחת", "שבכל", "הזבחים", "מתירות", "ומפגלות"]
def paragraph5 : List String := ["בית", "הלל", "אומרים", "אחת", "שבחטאת", "ואחת", "שבכל", "הזבחים", "מתרת", "ומפגלת"]
def paragraph6 : List String := ["מתקיף", "לה", "רב", "אושעיא", "אם", "כן", "ליתנייה", "גבי", "קולי", "בית", "שמאי", "וחומרי", "בית", "הלל"]
def paragraph7 : List String := ["אמר", "ליה", "רבא", "כי", "איתשיל", "להתירא", "איתשיל", "דהוו", "להו", "בית", "שמאי", "לחומרא:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev placements (hillel sinOffering : Bool) : Nat := if sinOffering && !hillel then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 43).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 3 = ["שתי", "מתנות", "שבחטאת"]) ∧
    (placements false s = 2 ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 20).take 5 = ["אחת", "שבחטאת", "ואחת", "שבכל", "הזבחים"]) ∧
    (placements true s = 1) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OnePlacementOrTwoForTheSinOffering
