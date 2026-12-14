import VerifiedTalmud.Catalog
/-! 15a:1–3. Within the time it is a doubt: impure, exempt from a sin-offering, liable to a provisional guilt-offering; the second flag marks the blood. That is after the time, and no provisional guilt-offering is brought. -/
namespace Talmud.TimeToDescendAndWashAtYavne
open Catalog

def paragraph1 : List String := ["שמא", "כרבי", "עקיבא", "אתם", "אומרים", "שמטמאה", "את", "בועלה", "אמרו", "לו", "לא", "שמענו"]
def paragraph2 : List String := ["אמר", "להם", "כך", "פרשו", "חכמים", "ביבנה", "לא", "שהתה", "כדי", "שתרד", "מן", "המטה", "ותדיח", "את", "פניה", "תוך", "זמן", "הוא", "זה", "וטמאין", "מספק", "ופטורין", "מקרבן", "וחייבין", "באשם", "תלוי"]
def paragraph3 : List String := ["שהתה", "כדי", "שתרד", "מן", "המטה", "ותדיח", "את", "פניה", "אחר", "הזמן", "הוא", "זה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev provisionalGuilt (waitedTime foundBlood : Bool) := !waitedTime && foundBlood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 2 = ["כרבי", "עקיבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 35).take 3 = ["וחייבין", "באשם", "תלוי"]) ∧
    (provisionalGuilt false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 46).take 4 = ["אחר", "הזמן", "הוא", "זה"]) ∧
    (provisionalGuilt true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TimeToDescendAndWashAtYavne
