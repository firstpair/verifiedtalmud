import VerifiedTalmud.Catalog
/-! 91b:3–4. The flags mark that he was in the east and that he wrote the east. She is excused only when she could not have had the bill read. In the mishna’s case she could, so the penalties apply. -/
namespace Talmud.WhatCouldSheHaveDone
open Catalog

def paragraph3 : List String := ["מתיב", "עולא", "מי", "אמרינן", "מאי", "הוה", "לה", "למיעבד", "והתנן", "כתב", "לשם", "מלכות", "שאינה", "הוגנת", "לשם", "מלכות", "מדי", "לשם", "מלכות", "יון", "לבנין", "הבית", "לחורבן", "הבית", "היה", "במזרח", "וכתב", "במערב", "במערב", "וכתב", "במזרח"]
def paragraph4 : List String := ["תצא", "מזה", "ומזה", "וכל", "הדרכים", "האלו", "בה", "ואמאי", "לימא", "מאי", "הוה", "לה", "למיעבד", "איבעי", "לה", "לאקרויי", "לגיטא"]

def words : List String := paragraph3 ++ paragraph4
abbrev misplaced (wasInEast wroteEast : Bool) := wasInEast != wroteEast
abbrev excused (billInvalid couldHaveHadItRead : Bool) := billInvalid && !couldHaveHadItRead

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["מתיב", "עולא"]) else
  false

theorem textualCase (e w : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 24).take 7 = ["היה", "במזרח", "וכתב", "במערב", "במערב", "וכתב", "במזרח"]) ∧
    (misplaced e w = true ↔ e ≠ w) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

theorem consequence (b c : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 44).take 4 = ["איבעי", "לה", "לאקרויי", "לגיטא"]) ∧
    (excused b c = true ↔ (b = true ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.WhatCouldSheHaveDone
