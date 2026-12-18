import VerifiedTalmud.Catalog
/-! 6b:1–2. The ox; the flag says whether it typically goes and damages. Its way is to go and damage. -/
namespace Talmud.OxWillProve
open Catalog

def paragraph1 : List String := ["שור", "יוכיח"]
def paragraph2 : List String := ["מה", "לשור", "שכן", "דרכו", "לילך", "ולהזיק"]

def words : List String := paragraph1 ++ paragraph2
abbrev refuted3220 (goesAndDamages : Bool) : Bool := goesAndDamages

theorem textualCase  :
    ((words.drop 0).take 2 = ["שור", "יוכיח"]) ∧
    (refuted3220 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 6 = ["מה", "לשור", "שכן", "דרכו", "לילך", "ולהזיק"]) ∧
    (refuted3220 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OxWillProve
