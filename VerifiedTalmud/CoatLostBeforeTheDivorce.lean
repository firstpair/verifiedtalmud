import VerifiedTalmud.Catalog
/-! 74b:5–6. The flags record Rabban Shimon ben Gamliel’s view, that she gave the coat itself, and that she gave its value. In the incident the coat was lost and the Sages ruled that she give its value. Rabban Shimon ben Gamliel of the Mishnah is taken as the second of that name. Since he said “my coat” specifically, the first tanna does not accept its value; only Rabban Shimon ben Gamliel allows it. -/
namespace Talmud.CoatLostBeforeTheDivorce
open Catalog

def paragraph5 : List String := ["אמר", "רבן", "שמעון", "בן", "גמליאל", "מעשה", "בצידן", "כו:", "מאי", "תנא", "דקתני", "מעשה"]
def paragraph6 : List String := ["חסורי", "מיחסרא", "והכי", "קתני", "אם", "אמר", "לה", "ע\"מ", "שתתני", "לי", "איצטליתי", "ואבדה", "איצטליתו", "איצטליתי", "דוקא", "קאמר", "לה", "רבן", "שמעון", "בן", "גמליאל", "אומר", "תתן", "לו", "את", "דמיה", "ואמר", "רבן", "שמעון", "בן", "גמליאל", "מעשה", "נמי", "בצידן", "באחד", "שאמר", "לאשתו", "הרי", "זה", "גיטך", "על", "מנת", "שתתני", "לי", "אצטליתי", "ואבדה", "אצטליתו", "ואמרו", "חכמים", "תתן", "לו", "את", "דמיה"]

def words : List String := paragraph5 ++ paragraph6
abbrev divorced (rsbgView gaveCoat gaveValue : Bool) := gaveCoat || (rsbgView && gaveValue)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 6 = ["אמר", "רבן", "שמעון", "בן", "גמליאל", "מעשה"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 8).take 4 = ["מאי", "תנא", "דקתני", "מעשה"]) ∧
    (divorced true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 25).take 4 = ["איצטליתי", "דוקא", "קאמר", "לה"]) ∧
    (divorced false false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.CoatLostBeforeTheDivorce
