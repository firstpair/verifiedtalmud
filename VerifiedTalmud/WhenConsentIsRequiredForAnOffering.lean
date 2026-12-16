import VerifiedTalmud.Catalog
/-! 21b:1–5. For a burnt offering set aside by another, consent at designation suffices without renewed consent at sacrifice on this reading. Ulla requires consent at atonement instead. The closing objection from another baraita remains separate. -/
namespace Talmud.WhenConsentIsRequiredForAnOffering
open Catalog

def paragraph1 : List String := ["לדעת", "יצא", "שלא", "לדעת", "לא", "יצא"]
def paragraph2 : List String := ["עולתו", "ושלמיו", "של", "פלוני", "עלי", "בין", "לדעת", "בין", "שלא", "לדעת", "יצא"]
def paragraph3 : List String := ["אמר", "לך", "שמואל", "כי", "תניא", "ההיא", "בשעת", "כפרה", "דאירצי", "בשעת", "הפרשה", "כי", "קאמינא", "אנא", "בשעת", "הפרשה"]
def paragraph4 : List String := ["ופליגא", "דעולא", "דאמר", "עולא", "לא", "חילקו", "בין", "חטאת", "לעולה", "אלא", "שחטאת", "צריכה", "דעת", "בשעת", "הפרשה", "ועולה", "אין", "צריכה", "דעת", "בשעת", "הפרשה", "אבל", "בשעת", "כפרה", "אידי", "ואידי", "לדעת", "יצא", "שלא", "לדעת", "לא", "יצא"]
def paragraph5 : List String := ["מיתיבי", "חטאתו", "ואשמו", "עולתו", "ושלמיו", "של", "פלוני", "עלי", "לדעת", "יצא", "שלא", "לדעת", "לא", "יצא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev burnt274 (shmuel early late : Bool) := if shmuel then early else late

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 1 = ["שמואל"]) else
  if p = «ulla» then decide ((words.drop 36).take 1 = ["עולא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 6).take 5 = ["עולתו", "ושלמיו", "של", "פלוני", "עלי"] ∧
     (words.drop 17).take 11 = ["אמר", "לך", "שמואל", "כי", "תניא", "ההיא", "בשעת", "כפרה", "דאירצי", "בשעת", "הפרשה"]) ∧
    (burnt274 true true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (e l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 33).take 2 = ["ופליגא", "דעולא"] ∧
     (words.drop 48).take 17 = ["ועולה", "אין", "צריכה", "דעת", "בשעת", "הפרשה", "אבל", "בשעת", "כפרה", "אידי", "ואידי", "לדעת", "יצא", "שלא", "לדעת", "לא", "יצא"]) ∧
    (burnt274 true e l ≠ burnt274 false e l ↔ e ≠ l) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

end Talmud.WhenConsentIsRequiredForAnOffering
