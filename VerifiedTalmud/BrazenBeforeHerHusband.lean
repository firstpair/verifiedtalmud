import VerifiedTalmud.Catalog
/-! 89b:11–13. The first flag marks that she accepted betrothal from another man. The second carries the presumption, from the statement in the next paragraph, that a wife is not brazen before her husband. Rav Hamnuna has several bearers and is not linked. The first flag marks a claim made before the husband. The second marks the premise that in his absence she is brazen. -/
namespace Talmud.BrazenBeforeHerHusband
open Catalog

def paragraph11 : List String := ["ופליגא", "דרב", "הונא", "דאמר", "רב", "הונא", "אשת", "איש", "שפשטה", "ידה", "וקיבלה", "קידושין", "מאחר", "מקודשת"]
def paragraph12 : List String := ["מדרב", "המנונא", "דאמר", "רב", "המנונא", "האשה", "שאמרה", "לבעלה", "גירשתני", "נאמנת", "חזקה", "אין", "אשה", "מעיזה", "פניה", "בפני", "בעלה"]
def paragraph13 : List String := ["ואידך", "כי", "אתמר", "דרב", "המנונא", "בפניו", "שלא", "בפניו", "מעיזה", "ומעיזה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev secondTakes (accepted presumedNotBrazen : Bool) := accepted && presumedNotBrazen
abbrev trusted (beforeHusband brazenInAbsence : Bool) := beforeHusband || !brazenInAbsence

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 4 = ["דאמר", "רב", "הונא", "אשת"]) else
  false

theorem textualCase (a p : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 6).take 8 = ["אשת", "איש", "שפשטה", "ידה", "וקיבלה", "קידושין", "מאחר", "מקודשת"]) ∧
    (secondTakes a p = true ↔ (a = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

theorem consequence (p b : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 37).take 4 = ["שלא", "בפניו", "מעיזה", "ומעיזה"]) ∧
    (trusted p b = false ↔ (p = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

end Talmud.BrazenBeforeHerHusband
