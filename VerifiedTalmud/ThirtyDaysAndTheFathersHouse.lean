import VerifiedTalmud.Catalog
/-! 71b:8–9. Abaye says an important woman enjoys the scent of her adornments for thirty days, so a vow against adorning up to thirty days does not force divorce. The number is the length of the vow in days. In the same city, a month he may keep her, two he must divorce; in another city, one festival he may keep her, three he must divorce. The flag is the same city; the number is months or festivals. -/
namespace Talmud.ThirtyDaysAndTheFathersHouse
open Catalog

def paragraph8 : List String := ["ובעשירות", "ל'", "יום:", "מאי", "שנא", "ל'", "יום", "אמר", "אביי", "שכן", "אשה", "חשובה", "נהנית", "מריח", "קשוטיה", "ל'", "יום:"]
def paragraph9 : List String := ["מתני׳", "המדיר", "את", "אשתו", "שלא", "תלך", "לבית", "אביה", "בזמן", "שהוא", "עמה", "בעיר", "חודש", "אחד", "יקיים", "שנים", "יוציא", "ויתן", "כתובה", "ובזמן", "שהוא", "בעיר", "אחרת", "רגל", "אחד", "יקיים", "שלשה", "יוציא", "ויתן", "כתובה"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayKeepWealthy (days : Nat) : Bool := decide (days ≤ 30)
abbrev mustDivorce (sameCity : Bool) (periods : Nat) : Bool := if sameCity then decide (2 ≤ periods) else decide (3 ≤ periods)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 7).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 8 = ["אמר", "אביי", "שכן", "אשה", "חשובה", "נהנית", "מריח", "קשוטיה"]) ∧
    (mayKeepWealthy d = true ↔ d ≤ 30) := by
  refine ⟨by decide, ?_⟩
  simp [mayKeepWealthy]

theorem consequence (n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 25).take 11 = ["בזמן", "שהוא", "עמה", "בעיר", "חודש", "אחד", "יקיים", "שנים", "יוציא", "ויתן", "כתובה"]) ∧
    ((mustDivorce true n = true ↔ 2 ≤ n) ∧ (mustDivorce false n = true ↔ 3 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  simp [mustDivorce]

end Talmud.ThirtyDaysAndTheFathersHouse
