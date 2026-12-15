import VerifiedTalmud.Catalog
/-! 33a:5–6. When the plaintiff’s oath lists three items and they deny with one general oath, they bring only one offering. When the witnesses’ own oath names wheat, barley and spelt, they are liable for each: three offerings. -/
namespace Talmud.OneOathForManyDenials
open Catalog

def paragraph5 : List String := ["משביע", "אני", "עליכם", "אם", "לא", "תבואו", "ותעידו", "שיש", "לי", "ביד", "פלוני", "פקדון", "חטין", "ושעורין", "וכוסמין", "שבועה", "שאין", "אנו", "יודעין", "לך", "עדות", "אין", "חייבין", "אלא", "אחת"]
def paragraph6 : List String := ["שבועה", "שאין", "אנו", "יודעין", "לך", "עדות", "שיש", "לך", "ביד", "פלוני", "חטין", "ושעורין", "וכוסמין", "חייבין", "על", "כל", "אחת", "ואחת"]

def words : List String := paragraph5 ++ paragraph6
abbrev offerings (items : Nat) (perItem : Bool) : Nat := if perItem then items else 1

theorem textualCase  :
    ((words.drop 21).take 4 = ["אין", "חייבין", "אלא", "אחת"]) ∧
    (offerings 3 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 6 = ["וכוסמין", "חייבין", "על", "כל", "אחת", "ואחת"]) ∧
    (offerings 3 true = 3 ∧ offerings 3 true ≠ offerings 3 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneOathForManyDenials
