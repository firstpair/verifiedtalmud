import VerifiedTalmud.Catalog
/-! 21a:5. The number is the edges removed, the flag that it was in one action. Rabbi Eliezer makes him liable once; the mishna counts five edges. Plain Rabbi Eliezer of the Mishnah is Rabbi Eliezer ben Hyrcanus. The arguments are as before. He holds it is a single prohibition, so one action carries one liability; separate actions are modeled as one liability for each edge. -/
namespace Talmud.OneActionForTheWholeBeard
open Catalog

def words : List String := ["רבי", "אליעזר", "אומר", "אם", "נטלן", "וכו':", "קסבר", "חד", "לאו", "הוא:"]

abbrev lashSets (edges : Nat) (oneAction : Bool) : Nat := if oneAction then 1 else edges

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 5 = ["רבי", "אליעזר", "אומר", "אם", "נטלן"]) ∧
    (lashSets 5 true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 3 = ["קסבר", "חד", "לאו"]) ∧
    (lashSets 5 false = 5 ∧ lashSets 5 true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneActionForTheWholeBeard
