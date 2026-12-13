import VerifiedTalmud.Catalog
/-! 10a:13. Two separate disputes about work on the intermediate festival days. -/
namespace Talmud.FestivalWorkAndCompletion
open Catalog

def words : List String := ["מיתיבי", "מעמידין", "תנור", "וכירים", "במועד", "ובלבד", "שלא", "יגמור", "מלאכתן", "דברי", "רבי", "אליעזר", "וחכמים", "אומרים", "אף", "יגמור", "רבי", "יהודה", "אומר", "משמו", "מעמידין", "את", "החדשה", "ומכבשין", "את", "הישנה", "ויש", "אומרים", "אין", "מכבשין", "כל", "עיקר"]

def setup (sages finish : Bool) := sages || !finish
def stone (report new chisel : Bool) := (new && !chisel) || (report && !new && chisel)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 2 = ["רבי", "יהודה"]) else
  false

theorem completion (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 11 = ["ובלבד", "שלא", "יגמור", "מלאכתן", "דברי", "רבי", "אליעזר", "וחכמים", "אומרים", "אף", "יגמור"]) ∧
    (setup true f ≠ setup false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem oldStone (n c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 16 = ["רבי", "יהודה", "אומר", "משמו", "מעמידין", "את", "החדשה", "ומכבשין", "את", "הישנה", "ויש", "אומרים", "אין", "מכבשין", "כל", "עיקר"]) ∧
    (stone true n c ≠ stone false n c ↔ n = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases c <;> decide

end Talmud.FestivalWorkAndCompletion
