import VerifiedTalmud.Catalog
/-! 101b:10–11. The second flag is the principle that one notionally hollows out the lintel to complete the measure. He says to learn three things from it. Count each as one. -/
namespace Talmud.HollowingToComplete
open Catalog

def paragraph10 : List String := ["ובהא", "פליגי", "דר\"מ", "סבר", "חוקקין", "להשלים", "ורבנן", "סברי", "אין", "חוקקין", "להשלים"]
def paragraph11 : List String := ["אמר", "רב", "ביבי", "בר", "אביי", "ש\"מ", "מהא", "מתניתא", "תלת", "ש\"מ", "חוקקין", "להשלים", "וש\"מ", "הדר", "ביה", "ר\"מ", "משערי", "גינה"]

def words : List String := paragraph10 ++ paragraph11
abbrev treatedAsFour (isFour hollowing : Bool) := isFour || hollowing

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 12).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 3).take 8 = ["סבר", "חוקקין", "להשלים", "ורבנן", "סברי", "אין", "חוקקין", "להשלים"]) ∧
    (treatedAsFour false h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 16).take 4 = ["ש\"מ", "מהא", "מתניתא", "תלת"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HollowingToComplete
