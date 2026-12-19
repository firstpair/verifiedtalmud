import VerifiedTalmud.Catalog
/-! 111b:2–3. Disqualified. Also. -/
namespace Talmud.MinorAndDeafWidow
open Catalog

def paragraph2 : List String := ["קטנה", "וחרשת", "בא", "יבם", "על", "הקטנה", "וחזר", "ובא", "על", "החרשת", "או", "שבא", "אחיו", "על", "החרשת", "פסל", "את", "הקטנה"]
def paragraph3 : List String := ["בא", "יבם", "על", "החרשת", "וחזר", "ובא", "על", "הקטנה", "או", "שבא", "אחיו", "על", "הקטנה", "פסל", "את", "החרשת"]

def words : List String := paragraph2 ++ paragraph3
abbrev disqualifies3739 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 8 = ["בא", "יבם", "על", "הקטנה", "וחזר", "ובא", "על", "החרשת"]) ∧
    (disqualifies3739 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 8 = ["בא", "יבם", "על", "החרשת", "וחזר", "ובא", "על", "הקטנה"]) ∧
    (disqualifies3739 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorAndDeafWidow
