import VerifiedTalmud.Catalog
/-! 66b:5–7. The first flag marks that the two told a scribe to write and the second that they signed it themselves. Shmuel rules that she leaves her husband but calls the matter one needing study. The first flag marks an agency of mere words and the second Rabbi Yose’s view, which Rabbi follows. Rabbi is Rabbi Judah the Prince. -/
namespace Talmud.WordsAreNotPassedToAnAgent
open Catalog

def paragraph5 : List String := ["גמ׳", "א\"ר", "ירמיה", "בר", "אבא", "שלחו", "ליה", "מבי", "רב", "לשמואל", "ילמדנו", "רבינו", "אמר", "לשנים", "כתבו", "ותנו", "גט", "לאשתי", "ואמרו", "לסופר", "וכתב", "וחתמו", "הן", "מהו", "שלח", "להו", "תצא", "והדבר", "צריך", "תלמוד"]
def paragraph6 : List String := ["מאי", "הדבר", "צריך", "תלמוד", "אילימא", "משום", "דהוו", "להו", "מילי", "ומספקא", "ליה", "מילי", "אי", "מימסרן", "לשליח", "אי", "לא", "מימסרן", "לשליח"]
def paragraph7 : List String := ["והאמר", "שמואל", "אמר", "רבי", "הלכה", "כר'", "יוסי", "דאמר", "מילי", "לא", "מימסרן", "לשליח"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev leaves (scribeWrote theySigned : Bool) := scribeWrote && theySigned
abbrev agentMayDelegate (wordsOnly yose : Bool) := !(wordsOnly && yose)

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 2).take 3 = ["ירמיה", "בר", "אבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["לשמואל"]) else
  if p = «rabi» then decide ((words.drop 51).take 2 = ["אמר", "רבי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 55).take 1 = ["יוסי"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 12 = ["ואמרו", "לסופר", "וכתב", "וחתמו", "הן", "מהו", "שלח", "להו", "תצא", "והדבר", "צריך", "תלמוד"]) ∧
    (leaves w s = true ↔ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (w y : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 56).take 5 = ["דאמר", "מילי", "לא", "מימסרן", "לשליח"]) ∧
    (agentMayDelegate w y = false ↔ w = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases y <;> decide

end Talmud.WordsAreNotPassedToAnAgent
