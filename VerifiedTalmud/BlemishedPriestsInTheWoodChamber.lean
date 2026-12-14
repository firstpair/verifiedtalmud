import VerifiedTalmud.Catalog
/-! 54a:8. The school of Rabbi Yishmael tells of two blemished priests; fire came out where the axe of one fell and consumed him. Rabbi Ḥelbo says the priest was busy with his axe. Only one of the two; so exactly one was consumed. -/
namespace Talmud.BlemishedPriestsInTheWoodChamber
open Catalog

def words : List String := ["מאי", "הוה", "עביד", "אמר", "רבי", "חלבו", "מתעסק", "בקרדומו", "היה", "תנא", "דבי", "רבי", "ישמעאל", "שני", "כהנים", "בעלי", "מומין", "היו", "מתליעין", "בעצים", "ונשמטה", "קרדומו", "של", "אחד", "מהם", "ונפלה", "שם", "ויצתה", "אש", "ואכלתו"]

abbrev survivors (priests burned : Nat) : Nat := priests - burned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 3).take 3 = ["אמר", "רבי", "חלבו"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 11).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 4 = ["שני", "כהנים", "בעלי", "מומין"]) ∧
    (s = survivors 2 1 → s = 1) := by
  refine ⟨by decide, ?_⟩
  unfold survivors
  omega

theorem consequence  :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 20).take 5 = ["ונשמטה", "קרדומו", "של", "אחד", "מהם"]) ∧
    (survivors 2 1 + 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlemishedPriestsInTheWoodChamber
