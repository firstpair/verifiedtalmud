import VerifiedTalmud.Catalog
/-! 18b:10–11. Act 0 is immersing a vessel together with its water, act 1 bringing water into contact with a ritual bath in a stone vessel. Rabbi forbids both and the Rabbis permit both. The mishna permits contact and forbids immersion, so it differs from Rabbi on contact and from the Rabbis on immersion. -/
namespace Talmud.ImmersingAVesselWithItsWater
open Catalog

def paragraph10 : List String := ["מני", "מתניתין", "לא", "רבי", "ולא", "רבנן", "דתניא", "אין", "מטבילין", "את", "הכלי", "על", "גב", "מימיו", "לטהרו", "ואין", "משיקין", "את", "המים", "בכלי", "אבן", "לטהרן", "דברי", "רבי", "וחכמים", "אומרים", "מטבילין", "כלי", "על", "גב", "מימיו", "לטהרו", "ומשיקין", "את", "המים", "בכלי", "אבן", "לטהרן"]
def paragraph11 : List String := ["מני", "אי", "רבי", "קשיא", "השקה", "אי", "רבנן", "קשיא", "הטבלה"]

def words : List String := paragraph10 ++ paragraph11
abbrev baraitaPermits (rabbiView : Bool) (act : Nat) : Bool := !rabbiView && act ≤ 1
abbrev mishnaPermits (act : Nat) : Bool := act == 1

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 3).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 7).take 17 = ["אין", "מטבילין", "את", "הכלי", "על", "גב", "מימיו", "לטהרו", "ואין", "משיקין", "את", "המים", "בכלי", "אבן", "לטהרן", "דברי", "רבי"]) ∧
    (baraitaPermits true 0 = false ∧ baraitaPermits true 1 = false ∧ baraitaPermits false 0 = true ∧ baraitaPermits false 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 39).take 8 = ["אי", "רבי", "קשיא", "השקה", "אי", "רבנן", "קשיא", "הטבלה"]) ∧
    (mishnaPermits 1 ≠ baraitaPermits true 1 ∧ mishnaPermits 0 ≠ baraitaPermits false 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImmersingAVesselWithItsWater
