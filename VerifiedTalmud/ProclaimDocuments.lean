import VerifiedTalmud.Catalog
/-! 20b:8–11. If the finder proclaimed the number, two would already suffice. Like Ravina’s coins, he proclaims documents without the number. -/
namespace Talmud.ProclaimDocuments
open Catalog

def paragraph8 : List String := ["אי", "הכי", "היינו", "תכריך", "תכריך", "כל", "חד", "וחד", "בראשה", "דחבריה", "אגודה", "דרמו", "אהדדי", "וכרוכות"]
def paragraph9 : List String := ["מאי", "מכריז", "מנין"]
def paragraph10 : List String := ["מאי", "אריא", "תלתא", "אפילו", "תרין", "נמי"]
def paragraph11 : List String := ["אלא", "כדאמר", "רבינא", "טבעא", "מכריז", "הכא", "נמי", "שטרי", "מכריז:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev countWorks2245 (n : Nat) : Bool := decide (2 ≤ n)
abbrev proclaims2245 (byCount : Bool) : String := if byCount then "number" else "documents"

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 25).take 1 = ["רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 17).take 6 = ["מאי", "אריא", "תלתא", "אפילו", "תרין", "נמי"]) ∧
    (countWorks2245 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 23).take 5 = ["אלא", "כדאמר", "רבינא", "טבעא", "מכריז"]) ∧
    (proclaims2245 false = "documents") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProclaimDocuments
