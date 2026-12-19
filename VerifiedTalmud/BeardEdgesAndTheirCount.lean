import VerifiedTalmud.Catalog
/-! 20b:9. Apply the definition of edge to the Mishnah’s two on either side and one below. Count sites only, without deciding how many penalties follow. With the lower tuft fixed as one and the two side counts equal, the five-site count determines each side uniquely. -/
namespace Talmud.BeardEdgesAndTheirCount
open Catalog

def words : List String := ["והמשחית", "פאת", "זקנו:", "ת\"ר", "פאת", "זקנו", "סוף", "זקנו", "ואיזהו", "סוף", "זקנו", "שבולת", "זקנו:"]

def context20ap10 : List String := ["על", "הראש", "שתים", "אחת", "מכאן", "ואחת", "מכאן", "על", "הזקן", "שתים", "מכאן", "ושתים", "מכאן", "ואחת", "מלמטה", "רבי", "אליעזר", "אומר", "אם", "ניטלו", "כולן", "כאחת", "אינו", "חייב", "אלא", "אחת"]
def edges (perSide below : Nat) := perSide + perSide + below

theorem textualCase  :
    ((words.drop 4).take 4 = ["פאת", "זקנו", "סוף", "זקנו"]) ∧
    ((context20ap10.drop 7).take 8 = ["על", "הזקן", "שתים", "מכאן", "ושתים", "מכאן", "ואחת", "מלמטה"] ∧ (edges 2 1 = 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (side : Nat) :
    ((words.drop 8).take 5 = ["ואיזהו", "סוף", "זקנו", "שבולת", "זקנו:"]) ∧
    ((context20ap10.drop 7).take 8 = ["על", "הזקן", "שתים", "מכאן", "ושתים", "מכאן", "ואחת", "מלמטה"] ∧ (edges side 1 = 5 ↔ side = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold edges
  omega

end Talmud.BeardEdgesAndTheirCount
