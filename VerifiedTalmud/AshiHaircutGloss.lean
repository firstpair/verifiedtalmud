import VerifiedTalmud.Catalog
/-! 22b:21. The two-word phrase occurs twice with only the question word between them. The question is followed by Rav Yehuda’s report from Shmuel. Rav Ashi’s more specific description comes after their gloss. -/
namespace Talmud.AshiHaircutGloss
open Catalog

def words : List String := ["מאי", "כסום", "יכסמו", "את", "ראשיהם", "תנא", "כמין", "תספורת", "לוליינית", "מאי", "תספורת", "לוליינית", "אמר", "רב", "יהודה", "אמר", "שמואל", "תספורתא", "יחידאה", "ה\"ד", "אמר", "רב", "אשי", "ראשו", "של", "זה", "בצד", "עיקרו", "של", "זה"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 7).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 1 = ["שמואל"]) else
  if p = «rav-ashi» then decide ((words.drop 22).take 1 = ["אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 3 = ["כמין", "תספורת", "לוליינית"] ∧
     (words.drop 9).take 3 = ["מאי", "תספורת", "לוליינית"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 2 = 9 ∧ hits.headD 0 + 3 = hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"] ∧
     (words.drop 17).take 2 = ["תספורתא", "יחידאה"] ∧
     (words.drop 20).take 3 = ["אמר", "רב", "אשי"]) ∧
    (hits.getLast?.getD 0 + 2 = 12 ∧ 16 < 17 ∧ 17 < 20) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshiHaircutGloss
