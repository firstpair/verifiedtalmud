import VerifiedTalmud.Catalog
/-! 53b:12. Compare the full eleven-word report with the closing words of the question to Ulla. The explanation about creation is included in both. Locate the right-hand and left-hand companions and the questioner. The first companion’s two-word name recurs in the question to Ulla. -/
namespace Talmud.ShmuelAndYohananOnTheBlessingForLight
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "אין", "מברכין", "על", "האור", "אלא", "במוצאי", "שבת", "הואיל", "ותחלת", "ברייתו", "הוא", "אמר", "ליה", "ההוא", "סבא", "ואיתימא", "רבה", "בר", "בר", "חנה", "ישר", "וכן", "אמר", "רבי", "יוחנן", "עולא", "הוה", "רכיב", "חמרא", "ואזיל", "והוה", "שקיל", "ואזיל", "רבי", "אבא", "מימיניה", "ורבה", "בר", "בר", "חנה", "משמאליה", "אמר", "ליה", "רבי", "אבא", "לעולא", "ודאי", "דאמריתו", "משמיה", "דרבי", "יוחנן", "אין", "מברכין", "על", "האור", "אלא", "במוצאי", "שבת", "הואיל", "ותחלת", "ברייתו", "הוא"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 5).take 11).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rabbi-abba» then decide ((words.drop 38).take 2 = ["רבי", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"] ∧
     (words.drop 5).take 7 = ["אין", "מברכין", "על", "האור", "אלא", "במוצאי", "שבת"] ∧
     (words.drop 53).take 3 = ["משמיה", "דרבי", "יוחנן"]) ∧
    (formula.length = 11 ∧ hits.length = 2 ∧ hits.getLast?.getD 0 + formula.length = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 3 = ["רבי", "אבא", "מימיניה"] ∧
     (words.drop 41).take 5 = ["ורבה", "בר", "בר", "חנה", "משמאליה"] ∧
     (words.drop 46).take 5 = ["אמר", "ליה", "רבי", "אבא", "לעולא"]) ∧
    (([38, 41, 46] : List Nat).Pairwise (· < ·) ∧ ((words.drop 38).take 3).take 2 = (((words.drop 46).take 5).drop 2).take 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelAndYohananOnTheBlessingForLight
