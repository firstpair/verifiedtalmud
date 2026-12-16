import VerifiedTalmud.Catalog
/-! 115a:1–4. The verse distinguishes the sacred day from the products. A rule excluding every product would conflict with the cited exception and the proposed transfer to lesser cases. Take the permission of Shabbat products as the premise. Under the stated inference permission follows for the products of the less stringent cases. The acts themselves remain outside this conclusion. -/
namespace Talmud.ShabbatAndTheProductsOfOtherProhibitions
open Catalog

def paragraph1 : List String := ["מעשה", "שבת", "ליתסרו", "דהא", "תיעבתי", "לך", "הוא"]
def paragraph2 : List String := ["אמר", "קרא", "(שמות", "לא,", "יד)", "כי", "קדש", "היא", "לכם", "היא", "קדש", "ואין", "מעשיה", "קדש"]
def paragraph3 : List String := ["חורש", "בשור", "ובחמור", "וחוסם", "פי", "פרה", "ודש", "בה", "ליתסרו", "דהא", "תיעבתי", "לך", "הוא"]
def paragraph4 : List String := ["השתא", "ומה", "שבת", "דחמירא", "מעשיה", "מותרים", "הני", "לא", "כל", "שכן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev transfers128 (strictAllowed lesserAllowed : Bool) := strictAllowed = true → lesserAllowed = true

theorem textualCase  :
    ((words.drop 0).take 3 = ["מעשה", "שבת", "ליתסרו"] ∧
     (words.drop 12).take 9 = ["כי", "קדש", "היא", "לכם", "היא", "קדש", "ואין", "מעשיה", "קדש"]) ∧
    (¬ transfers128 true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 34).take 10 = ["השתא", "ומה", "שבת", "דחמירא", "מעשיה", "מותרים", "הני", "לא", "כל", "שכן"]) ∧
    (transfers128 true b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ShabbatAndTheProductsOfOtherProhibitions
