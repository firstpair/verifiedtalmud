import VerifiedTalmud.Catalog
/-! 12b:1. The second כי introduces the explanation through Hezekiah’s prayer for the participants. The wording ends at בעד before specifying the beneficiary in full. A petition does not establish its outcome. -/
namespace Talmud.HezekiahsPetitionForThePassoverParticipants
open Catalog

def words : List String := ["(דה\"ב", "ל,", "יח)", "כי", "אכלו", "את", "הפסח", "בלא", "ככתוב", "כי", "התפלל", "חזקיהו", "עליהם", "לאמר", "ה'", "הטוב", "יכפר", "בעד"]

abbrev petitioner := «hezekiah»
abbrev prayer := words.drop 9
abbrev requestWords := prayer.drop 4

def inPassage (p : Person) : Bool :=
  if p = «hezekiah» then decide ((words.drop 11).take 1 = ["חזקיהו"]) else
  false

theorem textualCase  :
    (inPassage «hezekiah» = true ∧
     (words.drop 3).take 6 = ["כי", "אכלו", "את", "הפסח", "בלא", "ככתוב"] ∧
     (words.drop 9).take 4 = ["כי", "התפלל", "חזקיהו", "עליהם"]) ∧
    (petitioner = «hezekiah» ∧ prayer.take 4 = ["כי","התפלל","חזקיהו","עליהם"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hezekiah» = true ∧
     (words.drop 13).take 1 = ["לאמר"]) ∧
    (requestWords.length = 5 ∧ requestWords.drop 3 = ["יכפר","בעד"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HezekiahsPetitionForThePassoverParticipants
