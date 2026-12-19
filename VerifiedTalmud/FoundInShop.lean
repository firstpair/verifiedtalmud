import VerifiedTalmud.Catalog
/-! 26b:9–10. Fruit. The flag says whether tied; announce. -/
namespace Talmud.FoundInShop
open Catalog

def paragraph9 : List String := ["מתני׳", "מצא", "בחנות", "הרי", "אלו", "שלו", "בין", "התיבה", "ולחנוני", "של", "חנוני", "לפני", "שולחני", "הרי", "אלו", "שלו", "בין", "הכסא", "ולשולחני", "הרי", "אלו", "של", "שולחני"]
def paragraph10 : List String := ["הלוקח", "פירות", "מחבירו", "או", "ששילח", "לו", "חבירו", "פירות", "ומצא", "בהן", "מעות", "הרי", "אלו", "שלו", "אם", "היו", "צרורין", "נוטל", "ומכריז:"]

def words : List String := paragraph9 ++ paragraph10
abbrev finder5598 (tied : Bool) : Bool := !tied

theorem textualCase  :
    ((words.drop 23).take 3 = ["הלוקח", "פירות", "מחבירו"]) ∧
    (finder5598 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 5 = ["אם", "היו", "צרורין", "נוטל", "ומכריז:"]) ∧
    (finder5598 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoundInShop
