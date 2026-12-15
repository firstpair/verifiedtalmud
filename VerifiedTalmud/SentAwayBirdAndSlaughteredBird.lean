import VerifiedTalmud.Catalog
/-! 57a:8. The first flag says the bird is the one sent away, the second that it is the one slaughtered. “All clean birds you may eat” includes the bird sent away. The slaughtered bird is forbidden. Rabbi Yoḥanan cites this against Reish Lakish: were it forbidden while alive, the verse would not be needed after slaughter. -/
namespace Talmud.SentAwayBirdAndSlaughteredBird
open Catalog

def words : List String := ["איתיביה", "ר'", "יוחנן", "לריש", "לקיש", "(דברים", "יד,", "יא)", "כל", "צפור", "טהורה", "תאכלו", "לרבות", "את", "המשולחת", "וזה", "אשר", "לא", "תאכלו", "מהם", "לרבות", "את", "השחוטה", "ואי", "ס\"ד", "מחיים", "אסורה", "לאחר", "שחיטה", "מיבעיא", "מהו", "דתימא", "מידי", "דהוה", "אקדשים", "דמחיים", "אסירי", "ואתיא", "שחיטה", "ומכשרה", "להו", "קמ\"ל"]

abbrev mayEat (sentAway slaughtered : Bool) : Bool := sentAway && !slaughtered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 2 = ["לריש", "לקיש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 7 = ["כל", "צפור", "טהורה", "תאכלו", "לרבות", "את", "המשולחת"]) ∧
    (mayEat true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 8 = ["וזה", "אשר", "לא", "תאכלו", "מהם", "לרבות", "את", "השחוטה"]) ∧
    (mayEat f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SentAwayBirdAndSlaughteredBird
