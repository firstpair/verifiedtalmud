import VerifiedTalmud.Catalog
/-! 65b:12–13. The flags record a seizure and whether the reassurance is binding, the question on which Ameimar goes on to rule. Count the best land, the improvements and the produce as one each. -/
namespace Talmud.SaleWithoutGuaranteePromise
open Catalog

def paragraph12 : List String := ["ההוא", "גברא", "דזבין", "ליה", "ארעא", "לחבריה", "שלא", "באחריות", "חזייה", "דהוה", "קא", "עציב", "אמר", "ליה", "אמאי", "עציבת", "אי", "טרפו", "לה", "מינך", "מגבינא", "לך", "שופרא", "שבחא", "ופירי"]
def paragraph13 : List String := ["אמר", "אמימר"]

def words : List String := paragraph12 ++ paragraph13
abbrev pays (seized binding : Bool) := seized && binding

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 26).take 1 = ["אמימר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «amemar» = true ∧
     (words.drop 16).take 4 = ["אי", "טרפו", "לה", "מינך"]) ∧
    (pays false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «amemar» = true ∧
     (words.drop 20).take 5 = ["מגבינא", "לך", "שופרא", "שבחא", "ופירי"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SaleWithoutGuaranteePromise
