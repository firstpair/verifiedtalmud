import VerifiedTalmud.Catalog
/-! 90a:4. A hin is twelve log, so a third-hin is four log and a quarter-hin three. Erring by a quarter of the four-log measure gives exactly the three-log measure. The first flag marks measures that could be confused, the second that they are used in the Temple. In the Temple the priests are careful, so no decree was made. -/
namespace Talmud.ThirdAndQuarterHinInTheTemple
open Catalog

def words : List String := ["שלישית", "ההין", "רביעית", "ההין", "לא", "ליעביד", "כיון", "דהוו", "במקדש", "לא", "גזרו", "בהו", "רבנן", "במקדש", "נמי", "ליגזור", "כהנים", "זריזין", "הן:"]

abbrev hinLog : Nat := 12
abbrev forbidMeasure (nearMiss inTemple : Bool) : Bool := nearMiss && !inTemple

theorem textualCase  :
    ((words.drop 0).take 6 = ["שלישית", "ההין", "רביעית", "ההין", "לא", "ליעביד"]) ∧
    (hinLog / 3 - hinLog / 3 / 4 = hinLog / 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 6).take 7 = ["כיון", "דהוו", "במקדש", "לא", "גזרו", "בהו", "רבנן"]) ∧
    (forbidMeasure true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ThirdAndQuarterHinInTheTemple
