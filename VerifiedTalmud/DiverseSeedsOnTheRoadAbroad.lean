import VerifiedTalmud.Catalog
/-! 39a:11. The flags mark diverse kinds and sowing them together; one rabbi thought this forbidden outside the Land and wished to ban the man. Kinds: 0 diverse seeds, 1 diverse kinds in a vineyard. The other answered that his colleague did not understand these laws: outside the Land only vineyard mixtures are forbidden (the Gemara’s rule on this page), so the man sowing seeds did nothing forbidden. -/
namespace Talmud.DiverseSeedsOnTheRoadAbroad
open Catalog

def words : List String := ["רב", "חנן", "ורב", "ענן", "הוו", "שקלי", "ואזלי", "באורחא", "חזיוהו", "לההוא", "גברא", "דקא", "זרע", "זרעים", "בהדי", "הדדי", "א\"ל", "ניתי", "מר", "נשמתיה", "א\"ל", "לא", "חווריתו"]

abbrev forbiddenAbroad (diverseSeeds sownTogether : Bool) : Bool := diverseSeeds && sownTogether
abbrev abroadForbidden (kind : Nat) : Bool := kind == 1

def inPassage (p : Person) : Bool :=
  if p = «rav-hanan» then decide ((words.drop 0).take 3 = ["רב", "חנן", "ורב"]) else
  if p = «rav-anan» then decide ((words.drop 2).take 3 = ["ורב", "ענן", "הוו"]) else
  false

theorem textualCase (d s : Bool) :
    (inPassage «rav-hanan» = true ∧
     inPassage «rav-anan» = true ∧
     (words.drop 8).take 8 = ["חזיוהו", "לההוא", "גברא", "דקא", "זרע", "זרעים", "בהדי", "הדדי"]) ∧
    (forbiddenAbroad d s = true ↔ (d = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem consequence  :
    (inPassage «rav-hanan» = true ∧
     inPassage «rav-anan» = true ∧
     (words.drop 20).take 3 = ["א\"ל", "לא", "חווריתו"]) ∧
    (abroadForbidden 0 = false ∧ abroadForbidden 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DiverseSeedsOnTheRoadAbroad
