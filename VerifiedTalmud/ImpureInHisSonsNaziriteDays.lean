import VerifiedTalmud.Catalog
/-! 14a:5. The first flag marks impurity during the naziriteship taken on for the son, the second Rabbi Yoḥanan’s view. Rabbi Yoḥanan says it negates the days already counted. The flags are as before. Reish Lakish says it does not negate them. -/
namespace Talmud.ImpureInHisSonsNaziriteDays
open Catalog

def words : List String := ["נטמא", "בימי", "בנו", "רבי", "יוחנן", "אמר", "סותר", "ריש", "לקיש", "אמר", "אינו", "סותר"]

abbrev negatesCount (impureInSonsDays followsYochanan : Bool) : Bool := impureInSonsDays && followsYochanan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 4 = ["רבי", "יוחנן", "אמר", "סותר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 3 = ["ריש", "לקיש", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 4 = ["רבי", "יוחנן", "אמר", "סותר"]) ∧
    (negatesCount true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 5 = ["ריש", "לקיש", "אמר", "אינו", "סותר"]) ∧
    (negatesCount t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ImpureInHisSonsNaziriteDays
