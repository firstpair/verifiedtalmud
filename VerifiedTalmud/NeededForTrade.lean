import VerifiedTalmud.Catalog
/-! 49b:9. The first flag marks that the Torah scholars are needed for business, the second hostility. Because they need the scholars for trade, they do not kill them. Plain Rabbi Eliezer of a baraita is taken to be Rabbi Eliezer ben Hyrcanus. The flags are as before. Without the need for trade, their hostility would lead them to kill. -/
namespace Talmud.NeededForTrade
open Catalog

def words : List String := ["תניא", "רבי", "אליעזר", "אומר", "אילמלא", "אנו", "צריכין", "להם", "למשא", "ומתן", "היו", "הורגין", "אותנו"]

abbrev wouldKill (neededForTrade hostile : Bool) : Bool := hostile && !neededForTrade

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 6 = ["אילמלא", "אנו", "צריכין", "להם", "למשא", "ומתן"]) ∧
    (wouldKill true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 3 = ["היו", "הורגין", "אותנו"]) ∧
    (wouldKill false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.NeededForTrade
