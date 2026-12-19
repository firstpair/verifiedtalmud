import VerifiedTalmud.Catalog
/-! 44a:4. The flag says whether wine. Does not negate. -/
namespace Talmud.NaziriteThreeProhibitions
open Catalog

def words : List String := ["מתני׳", "שלשה", "מינין", "אסורין", "בנזיר", "הטומאה", "והתגלחת", "והיוצא", "מן", "הגפן", "חומר", "בטומאה", "ובתגלחת", "מביוצא", "מן", "הגפן", "שהטומאה", "והתגלחת", "סותרין", "והיוצא", "מן", "הגפן", "אינו", "סותר"]

abbrev negates4271 (wine : Bool) : Bool := !wine

theorem textualCase  :
    ((words.drop 16).take 3 = ["שהטומאה", "והתגלחת", "סותרין"]) ∧
    (negates4271 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 5 = ["והיוצא", "מן", "הגפן", "אינו", "סותר"]) ∧
    (negates4271 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziriteThreeProhibitions
