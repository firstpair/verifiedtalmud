import VerifiedTalmud.Catalog
/-! 7a:12–14. The flags mark slaughter for the sake of a burnt offering and slaughter on behalf of someone obligated in a sin offering. Rava: for a burnt offering it is invalid. Same flags. Slaughtered for someone who owes a sin offering it is invalid; for someone who owes only a burnt offering it is valid. -/
namespace Talmud.SinOfferingForTheWrongPurpose
open Catalog

def paragraph12 : List String := ["אמר", "רבא", "חטאת", "ששחטה", "לשם", "חטאת", "כשירה", "לשם", "עולה", "פסולה"]
def paragraph13 : List String := ["מאי", "טעמא", "(ויקרא", "ד,", "לג)", "ושחט", "אותה", "לחטאת", "אמר", "רחמנא", "והרי", "חטאת", "לשם", "חטאת", "נשחטה", "לשם", "עולה", "פסולה"]
def paragraph14 : List String := ["ואמר", "רבא", "חטאת", "ששחטה", "על", "מי", "שמחוייב", "חטאת", "פסולה", "על", "מי", "שמחוייב", "עולה", "כשרה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev chatatValid (asOlah forChatatDebtor : Bool) : Bool := !asOlah && !forChatatDebtor

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["חטאת", "ששחטה", "לשם", "חטאת", "כשירה", "לשם", "עולה", "פסולה"]) ∧
    (chatatValid true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 37).take 5 = ["על", "מי", "שמחוייב", "עולה", "כשרה"]) ∧
    (chatatValid false d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SinOfferingForTheWrongPurpose
