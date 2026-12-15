import VerifiedTalmud.Catalog
/-! 66a:5. She speaks of recovery. If this were an enforceable promise, the proposed duty would depend on recovery. He treats it as reassurance only. Under his reading even recovery creates no duty to remarry from this statement. -/
namespace Talmud.ZevidOnTheAssuranceOfRemarriage
open Catalog

def words : List String := ["ההוא", "שכיב", "מרע", "דכתב", "לה", "גיטא", "לדביתהו", "אנגיד", "ואתנח", "אמרה", "ליה", "אמאי", "קא", "מתנחת", "אי", "קיימת", "דידך", "אנא", "אמר", "רב", "זביד", "פטומי", "מילי", "בעלמא", "הוא"]

abbrev undertaking (recovered bindingPromise : Bool) := recovered && bindingPromise

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 19).take 2 = ["רב", "זביד"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 14).take 4 = ["אי", "קיימת", "דידך", "אנא"]) ∧
    (undertaking r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 18).take 7 = ["אמר", "רב", "זביד", "פטומי", "מילי", "בעלמא", "הוא"]) ∧
    (undertaking r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ZevidOnTheAssuranceOfRemarriage
