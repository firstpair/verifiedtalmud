import VerifiedTalmud.Catalog
/-! 18a:9. The king neither judges nor is judged, unlike the High Priest, who judges and is judged. The first flag marks the king, the second the High Priest. Rabbi Yehuda (bar Ilai): if he wishes to do so, he is remembered for good; the Sages forbid it. The flag marks his wish. -/
namespace Talmud.TheKingNeitherJudgesNorIsJudged
open Catalog

def words : List String := ["המלך", "לא", "דן", "ולא", "דנין", "אותו", "לא", "מעיד", "ולא", "מעידין", "אותו", "לא", "חולץ", "ולא", "חולצין", "לאשתו", "לא", "מייבם", "ולא", "מייבמין", "לאשתו", "רבי", "יהודה", "אומר", "אם", "רצה", "לחלוץ", "או", "לייבם", "זכור", "לטוב", "אמרו", "לו", "אין", "שומעין", "לו"]

abbrev judges (king highPriest : Bool) : Bool := !king || highPriest
abbrev mayPerform (p : Person) (wants : Bool) : Bool := decide (p = «rabbi-yehudah-b-ilai») && wants

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["המלך", "לא", "דן", "ולא", "דנין", "אותו"]) ∧
    (judges true false = false ∧ judges false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 2 = ["זכור", "לטוב"]) ∧
    (mayPerform «rabbi-yehudah-b-ilai» w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheKingNeitherJudgesNorIsJudged
