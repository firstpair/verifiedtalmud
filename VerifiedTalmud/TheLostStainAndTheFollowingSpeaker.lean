import VerifiedTalmud.Catalog
/-! 61a:21. Count distinct members of the stated set applied once. This accounts for the anonymous teaching before the next speaker is introduced. The five words following the anonymous conclusion introduce the next speaker and end with the speech verb. His answer lies beyond the line. -/
namespace Talmud.TheLostStainAndTheFollowingSpeaker
open Catalog

def words : List String := ["תנו", "רבנן", "בגד", "שאבד", "בו", "כתם", "מעביר", "עליו", "שבעה", "סממנין", "ומבטלו", "רבי", "שמעון", "בן", "אלעזר", "אומר"]

abbrev remaining109 (applied : Nat) := 7 - applied

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 11).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 2).take 9 = ["בגד", "שאבד", "בו", "כתם", "מעביר", "עליו", "שבעה", "סממנין", "ומבטלו"]) ∧
    (a ≤ 7 → a + remaining109 a = 7 ∧ (remaining109 a = 0 ↔ a = 7)) := by
  refine ⟨by decide, ?_⟩
  unfold remaining109
  omega

theorem consequence  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 10).take 6 = ["ומבטלו", "רבי", "שמעון", "בן", "אלעזר", "אומר"]) ∧
    (words.length = 16 ∧ words.drop 15 = [words.getLast!]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheLostStainAndTheFollowingSpeaker
