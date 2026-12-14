import VerifiedTalmud.Catalog
/-! 50a:4–6. Rabbi Yoḥanan reads the anonymous mishna to exclude one blind in one eye from judging. The first flag marks such blindness, the second following that mishna. Monetary cases are judged by day and may be concluded at night, so sight is not required throughout. The first flag marks a case begun by day, the second a monetary case. -/
namespace Talmud.BlindNeighborWhoJudged
open Catalog

def paragraph4 : List String := ["ההוא", "סמיא", "דהוה", "בשבבותיה", "דרבי", "יוחנן", "דהוה", "קדיין", "דינא", "ולא", "קאמר", "ליה", "ולא", "מידי", "היכי", "עביד", "הכי", "והאמר", "רבי", "יוחנן", "הלכה", "כסתם", "משנה"]
def paragraph5 : List String := ["ותנן", "כל", "הכשר", "לדון", "כשר", "להעיד", "ויש", "כשר", "להעיד", "ואין", "כשר", "לדון", "ואמרינן", "לאתויי", "מאי", "ואמר", "רבי", "יוחנן", "לאתויי", "סומא", "באחת", "מעיניו"]
def paragraph6 : List String := ["רבי", "יוחנן", "סתמא", "אחרינא", "אשכח", "דתנן", "דיני", "ממונות", "דנין", "ביום", "וגומרין", "בלילה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev fitToJudge (blindInOneEye followsThatMishnah : Bool) := !blindInOneEye || !followsThatMishnah
abbrev mayFinishAtNight (begunByDay monetary : Bool) := begunByDay && monetary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["דרבי", "יוחנן", "דהוה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 7 = ["ואמר", "רבי", "יוחנן", "לאתויי", "סומא", "באחת", "מעיניו"]) ∧
    (fitToJudge true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 51).take 6 = ["דיני", "ממונות", "דנין", "ביום", "וגומרין", "בלילה"]) ∧
    (mayFinishAtNight true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BlindNeighborWhoJudged
