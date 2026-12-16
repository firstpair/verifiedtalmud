import VerifiedTalmud.Catalog
/-! 21a:1. The second citation from Daniel gives the span in months, with the two final words specifying twelve. Use whole months measured from the beginning of the extension. The cited interval supplies a twelve-month example. -/
namespace Talmud.TheTwelveMonthsOfTranquility
open Catalog

def words : List String := ["הן", "תהוי", "ארכא", "לשלותיך", "וכתיב", "(דניאל", "ד,", "כה)", "כלא", "מטא", "על", "נבוכדנצר", "מלכא", "וכתיב", "(דניאל", "ד,", "כו)", "לקצת", "ירחין", "תרי", "עשר"]

abbrev elapsed158 (start now : Nat) := start + 12 ≤ now

def inPassage (p : Person) : Bool :=
  if p = «daniel» then decide ((words.drop 5).take 1 = ["(דניאל"]) else
  if p = «nebuchadnezzar» then decide ((words.drop 11).take 1 = ["נבוכדנצר"]) else
  false

theorem textualCase  :
    (inPassage «daniel» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 4).take 9 = ["וכתיב", "(דניאל", "ד,", "כה)", "כלא", "מטא", "על", "נבוכדנצר", "מלכא"] ∧
     (words.drop 13).take 8 = ["וכתיב", "(דניאל", "ד,", "כו)", "לקצת", "ירחין", "תרי", "עשר"]) ∧
    ((words.filter (· == "(דניאל")).length = 2 ∧ words.drop (words.length - 3) = ["ירחין","תרי","עשר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a m : Nat) :
    (inPassage «daniel» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 0).take 4 = ["הן", "תהוי", "ארכא", "לשלותיך"] ∧
     (words.drop 17).take 4 = ["לקצת", "ירחין", "תרי", "עשר"]) ∧
    ((¬ elapsed158 a m ∧ elapsed158 a (m+1)) ↔ m = a+11) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed158
  omega

end Talmud.TheTwelveMonthsOfTranquility
