import VerifiedTalmud.Catalog
/-! 13a:9. The flag says whether the match had been arranged. One case was arranged, the other not. -/
namespace Talmud.ArrangedOrNot
open Catalog

def words : List String := ["ואלא", "קשיא", "הך", "דקדשה", "בגזל", "ובחמס", "ובגניבה", "או", "שחטף", "סלע", "מידה", "וקדשה", "מקודשת", "אלא", "לאו", "שמע", "מינה", "הא", "דשדיך", "הא", "דלא", "שדיך"]

abbrev betrothed2755 (arranged : Bool) : Bool := arranged

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואלא", "קשיא", "הך", "דקדשה", "בגזל"]) ∧
    (betrothed2755 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 9 = ["אלא", "לאו", "שמע", "מינה", "הא", "דשדיך", "הא", "דלא", "שדיך"]) ∧
    (betrothed2755 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArrangedOrNot
