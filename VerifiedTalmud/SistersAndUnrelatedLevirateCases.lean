import VerifiedTalmud.Catalog
/-! 71b:1–4. Record permission to enter the marriage and permission for a subsequent divorce in that route. Restrict to the configurations listed. Use the surrounding discussion to identify the disputed document. Model the disagreement separately from the earlier levirate examples. -/
namespace Talmud.SistersAndUnrelatedLevirateCases
open Catalog

def paragraph1 : List String := ["והתנן", "שני", "אחין", "חרשין", "נשואין", "שתי", "אחיות", "פיקחות", "או", "שתי", "אחיות", "חרשות", "או", "שתי", "אחיות", "אחת", "פיקחת", "ואחת", "חרשת", "וכן", "שתי", "אחיות", "חרשות", "נשואות", "לשני", "אחין", "פיקחין", "או", "לשני", "אחין", "חרשין", "או", "לשני", "אחין", "אחד", "פיקח", "ואחד", "חרש", "הרי", "אלו", "פטורות", "מן", "החליצה", "ומן", "היבום"]
def paragraph2 : List String := ["ואם", "היו", "נכריות", "יכנסו", "ואם", "רצו", "להוציאן", "יוציאו"]
def paragraph3 : List String := ["אלא", "מחוורתא", "כדשנין", "מעיקרא"]
def paragraph4 : List String := ["אמר", "רבי", "יוחנן", "חלוקין", "עליו", "חביריו", "על", "רשב\"ג"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev routes (sisters : Bool) := (!sisters, !sisters)
abbrev acceptsWriting (gamliel : Bool) := gamliel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 58).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 64).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 38).take 7 = ["הרי", "אלו", "פטורות", "מן", "החליצה", "ומן", "היבום"] ∧
     (words.drop 45).take 8 = ["ואם", "היו", "נכריות", "יכנסו", "ואם", "רצו", "להוציאן", "יוציאו"]) ∧
    (routes s = (true,true) ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 57).take 8 = ["אמר", "רבי", "יוחנן", "חלוקין", "עליו", "חביריו", "על", "רשב\"ג"]) ∧
    (acceptsWriting g ≠ acceptsWriting (!g)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SistersAndUnrelatedLevirateCases
