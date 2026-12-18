import VerifiedTalmud.Catalog
/-! 3a:13. The flags say whether they saw the vision and whether their guardian angels saw it. Their angels saw. -/
namespace Talmud.TheirAngelsSaw
open Catalog

def words : List String := ["וכי", "מאחר", "דלא", "חזו", "מ\"ט", "איבעיתו", "אע\"ג", "דאינהו", "לא", "חזו", "מזלייהו", "חזו"]

abbrev frightened2466 (sawThemselves angelSaw : Bool) : Bool := sawThemselves || angelSaw

theorem textualCase  :
    ((words.drop 0).take 6 = ["וכי", "מאחר", "דלא", "חזו", "מ\"ט", "איבעיתו"]) ∧
    (frightened2466 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["אע\"ג", "דאינהו", "לא", "חזו", "מזלייהו", "חזו"]) ∧
    (frightened2466 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheirAngelsSaw
