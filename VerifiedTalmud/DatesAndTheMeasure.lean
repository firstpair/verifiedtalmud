import VerifiedTalmud.Catalog
/-! 80a:1–2. The passage leaves it standing. An unanswered question is not settled in this model. Let i and d be the values of an issar and a dinar in one unit. Ulla reports two opinions without assigning them. -/
namespace Talmud.DatesAndTheMeasure
open Catalog

def paragraph1 : List String := ["רבי", "אבא", "אמרי", "בי", "רב", "אפי'", "שיגרא", "דתמרי", "בעי", "רב", "ביבי", "חובצא", "דתמרי", "מאי", "תיקו"]
def paragraph2 : List String := ["לא", "אכלה", "דרך", "כבוד", "מאי", "אמר", "עולא", "פליגי", "בה", "תרי", "אמוראי", "במערבא", "חד", "אמר", "בכאיסר", "וחד", "אמר", "בכדינר"]

def words : List String := paragraph1 ++ paragraph2
abbrev settled (asked answered : Bool) := asked && answered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 2 = ["רבי", "אבא"]) else
  if p = «ulla» then decide ((words.drop 21).take 1 = ["עולא"]) else
  false

theorem textualCase (q : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 11).take 4 = ["חובצא", "דתמרי", "מאי", "תיקו"]) ∧
    (settled q false = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (i d x : Nat) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 27).take 6 = ["חד", "אמר", "בכאיסר", "וחד", "אמר", "בכדינר"]) ∧
    (i < d → (x = i ∨ x = d) → i ≤ x ∧ x ≤ d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DatesAndTheMeasure
