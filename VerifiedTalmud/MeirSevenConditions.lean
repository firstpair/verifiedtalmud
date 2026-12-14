import VerifiedTalmud.Catalog
/-! 63a:2. Count each occurrence of the temporal marker before Rabbi Meir’s explicit ruling. Read the word immediately following each temporal marker, keeping the first-person and second-person forms separate. -/
namespace Talmud.MeirSevenConditions
open Catalog

def words : List String := ["רבי", "מאיר", "דתניא", "האומר", "לאשה", "הרי", "את", "מקודשת", "לי", "לאחר", "שאתגייר", "לאחר", "שתתגיירי", "לאחר", "שאשתחרר", "לאחר", "שתשתחררי", "לאחר", "שימות", "בעליך", "לאחר", "שתמות", "אחותיך", "לאחר", "שיחלוץ", "לך", "יבמיך", "אינה", "מקודשת", "רבי", "מאיר", "אומר", "מקודשת", "רבי", "יוחנן", "הסנדלר", "אומר", "אינה", "מקודשת"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 9).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 1 = ["מאיר"]) else
  if p = «rabbi-yohanan-hasandlar» then decide ((words.drop 34).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yohanan-hasandlar» = true ∧
     (words.drop 9).take 4 = ["לאחר", "שאתגייר", "לאחר", "שתתגיירי"] ∧
     (words.drop 23).take 4 = ["לאחר", "שיחלוץ", "לך", "יבמיך"]) ∧
    (hits.length = 7 ∧ hits.reverse.headD 0 < 30) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yohanan-hasandlar» = true ∧
     (words.drop 13).take 4 = ["לאחר", "שאשתחרר", "לאחר", "שתשתחררי"] ∧
     (words.drop 17).take 6 = ["לאחר", "שימות", "בעליך", "לאחר", "שתמות", "אחותיך"]) ∧
    (hits.map (fun n => letters (words.getD (n+1) "")) = ["שאתגייר","שתתגיירי","שאשתחרר","שתשתחררי","שימות","שתמות","שיחלוץ"].map letters) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeirSevenConditions
