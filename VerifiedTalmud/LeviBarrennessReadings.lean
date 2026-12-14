import VerifiedTalmud.Catalog
/-! 44b:7–8. Count the formula twice before Rabbi Yehoshua ben Levi’s attribution and once after it. Read the two words immediately after the last four-word formula. -/
namespace Talmud.LeviBarrennessReadings
open Catalog

def paragraph7 : List String := ["אמר", "ר\"ל", "מאי", "דכתיב", "(דברים", "ז,", "יד)", "לא", "יהיה", "בך", "עקר", "ועקרה", "ובבהמתך", "אימתי", "לא", "יהיה", "בך", "עקר", "בזמן", "שבבהמתך"]
def paragraph8 : List String := ["אמר", "רבי", "יהושע", "בן", "לוי", "לא", "יהיה", "בך", "עקר", "מן", "התלמידים", "ועקרה", "שלא", "תהא", "תפלתך", "עקורה", "לפני", "המקום", "אימתי", "בזמן", "שאתה", "משים", "עצמך", "כבהמה"]

def words : List String := paragraph7 ++ paragraph8
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 7).take 4).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 1 = ["ר\"ל"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 22).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 4 = ["אמר", "ר\"ל", "מאי", "דכתיב"] ∧
     (words.drop 20).take 5 = ["אמר", "רבי", "יהושע", "בן", "לוי"]) ∧
    (hits.length = 3 ∧ (hits.filter (· < 22)).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 25).take 6 = ["לא", "יהיה", "בך", "עקר", "מן", "התלמידים"] ∧
     (words.drop 31).take 5 = ["ועקרה", "שלא", "תהא", "תפלתך", "עקורה"]) ∧
    (letters (words.getD (hits.reverse.headD 0 + 4) "") = letters "מן" ∧ letters (words.getD (hits.reverse.headD 0 + 5) "") = letters "התלמידים") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviBarrennessReadings
