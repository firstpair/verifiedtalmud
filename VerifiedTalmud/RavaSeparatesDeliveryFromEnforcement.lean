import VerifiedTalmud.Catalog
/-! 70b:16–18. Compare entry with the later or simultaneous moment of rest under the purchaser’s stated condition. In Rava’s analogy hold judicial enforcement unavailable. Actual transfer gives the agreed item its fee status. This is the premise for the comparison to a sale. -/
namespace Talmud.RavaSeparatesDeliveryFromEnforcement
open Catalog

def paragraph16 : List String := ["באומר", "לא", "תיקני", "לי", "גניבותיך", "עד", "שתנוח"]
def paragraph17 : List String := ["רבא", "אמר", "לעולם", "כרמי", "בר", "חמא", "אתנן", "אסרה", "תורה", "ואפילו", "בא", "על", "אמו", "ואי", "תבעה", "ליה", "קמן", "בדינא", "מי", "אמרינן", "ליה", "קום", "הב", "לה", "אתנן"]
def paragraph18 : List String := ["אלא", "אע\"ג", "דכי", "קא", "תבעה", "ליה", "בדינא", "לא", "אמרינן", "ליה", "זיל", "הב", "לה", "כיון", "דכי", "יהיב", "לה", "הוי", "אתנן", "הכא", "נמי", "אע\"ג", "דלענין", "תשלומין", "אי", "תבע", "בדינא", "קמן", "לא", "אמרינן", "ליה", "זיל", "שלים"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev acquisition (entry rest : Nat) (waitForRest : Bool) := if waitForRest then rest else entry
abbrev fee (agreed delivered : Bool) := agreed && delivered

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 1 = ["רבא"]) else
  if p = «rami-b-hama» then decide ((words.drop 10).take 3 = ["כרמי", "בר", "חמא"]) else
  false

theorem textualCase (e r : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 1).take 6 = ["לא", "תיקני", "לי", "גניבותיך", "עד", "שתנוח"]) ∧
    (e ≤ r → (acquisition e r false ≠ acquisition e r true ↔ e < r)) := by
  refine ⟨by decide, ?_⟩
  simp [acquisition] <;> omega

theorem consequence (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 7).take 6 = ["רבא", "אמר", "לעולם", "כרמי", "בר", "חמא"] ∧
     (words.drop 39).take 12 = ["לא", "אמרינן", "ליה", "זיל", "הב", "לה", "כיון", "דכי", "יהיב", "לה", "הוי", "אתנן"]) ∧
    (fee true g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RavaSeparatesDeliveryFromEnforcement
