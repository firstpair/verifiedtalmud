import VerifiedTalmud.Catalog
/-! 58a:15–16. The first flag says the opinions rest on reasoning, the second that they rest on received tradition. Ben Azzai claimed all the Sages were like garlic peel to him, so reasoning he could have judged. Same flags. Rabbi Yoḥanan says each opinion was a tradition from Haggai, Zechariah and Malachi, which no reasoning can weigh. -/
namespace Talmud.BenAzzaiAndTheTraditionFromTheProphets
open Catalog

def paragraph15 : List String := ["וליחזי", "טעמיה", "דמאן", "מסתבר", "וכי", "תימא", "לא", "מצי", "קאי", "אטעמייהו", "והתניא", "בן", "עזאי", "אומר", "כל", "חכמי", "ישראל", "דומין", "עלי", "כקליפת", "השום", "חוץ", "מן", "הקרח", "הזה"]
def paragraph16 : List String := ["א\"ר", "יוחנן", "מפי", "השמועה", "אמרוה", "מפי", "חגי", "זכריה", "ומלאכי"]

def words : List String := paragraph15 ++ paragraph16
abbrev couldDecide (byReasoning byTradition : Bool) : Bool := byReasoning && !byTradition

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 11).take 2 = ["בן", "עזאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 1 = ["יוחנן"]) else
  if p = «haggai» then decide ((words.drop 31).take 1 = ["חגי"]) else
  if p = «zechariah» then decide ((words.drop 32).take 1 = ["זכריה"]) else
  if p = «malachi» then decide ((words.drop 33).take 1 = ["ומלאכי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «haggai» = true ∧
     inPassage «zechariah» = true ∧
     inPassage «malachi» = true ∧
     (words.drop 14).take 11 = ["כל", "חכמי", "ישראל", "דומין", "עלי", "כקליפת", "השום", "חוץ", "מן", "הקרח", "הזה"]) ∧
    (couldDecide true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (r : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «haggai» = true ∧
     inPassage «zechariah» = true ∧
     inPassage «malachi» = true ∧
     (words.drop 27).take 7 = ["מפי", "השמועה", "אמרוה", "מפי", "חגי", "זכריה", "ומלאכי"]) ∧
    (couldDecide r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BenAzzaiAndTheTraditionFromTheProphets
