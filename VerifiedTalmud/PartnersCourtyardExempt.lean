import VerifiedTalmud.Catalog
/-! 14a:8–9. The flag says whether it is shared. The sources conflict. -/
namespace Talmud.PartnersCourtyardExempt
open Catalog

def paragraph8 : List String := ["קתני", "מיהת", "חצר", "השותפין", "והבקעה", "פטור", "בה", "על", "השן", "ועל", "הרגל"]
def paragraph9 : List String := ["קשיא", "אהדדי"]

def words : List String := paragraph8 ++ paragraph9
abbrev liable3510 (partnersYard : Bool) : Bool := !partnersYard

theorem textualCase  :
    ((words.drop 2).take 9 = ["חצר", "השותפין", "והבקעה", "פטור", "בה", "על", "השן", "ועל", "הרגל"]) ∧
    (liable3510 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 2 = ["קשיא", "אהדדי"]) ∧
    (liable3510 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartnersCourtyardExempt
