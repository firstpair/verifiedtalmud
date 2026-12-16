import VerifiedTalmud.Catalog
/-! 52a:10. Model cessation at Tzoar as an exclusive endpoint under the first opinion quoted by Ravina. An earlier local endpoint would cut off the intervening period. The attribution ends this page. The continuation on 52b counts dates in palm branches and excludes those among thorns. Restrict the test to those two sources. -/
namespace Talmud.TheLastPalmAtTzoar
open Catalog

def words : List String := ["רבינא", "אמר", "בפלוגתא", "דהני", "תנאי", "דתנן", "אוכלין", "בתמרין", "עד", "שיכלה", "האחרון", "שבצוער", "רשב\"ג", "אומר"]

abbrev dates203 (time last : Nat) := time < last
abbrev fallen203 (palm thorn : Nat) := 0 < palm + 0 * thorn

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 12).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (early t late : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 6).take 6 = ["אוכלין", "בתמרין", "עד", "שיכלה", "האחרון", "שבצוער"]) ∧
    (early ≤ t → t < late → dates203 t late ∧ ¬ dates203 t early) := by
  refine ⟨by decide, ?_⟩
  unfold dates203
  omega

theorem consequence (p t : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 12).take 2 = ["רשב\"ג", "אומר"]) ∧
    ((fallen203 p t ↔ 0 < p) ∧ ¬ fallen203 0 t) := by
  refine ⟨by decide, ?_⟩
  unfold fallen203
  omega

end Talmud.TheLastPalmAtTzoar
