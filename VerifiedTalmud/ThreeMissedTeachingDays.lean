import VerifiedTalmud.Catalog
/-! 111b:20. Number the three days of Rav Hiyya bar Adda’s absence starting at one. No calendar date is assumed. Count elapsed intervals between days of absence before the teacher returned to Reish Lakish. -/
namespace Talmud.ThreeMissedTeachingDays
open Catalog

def words : List String := ["רב", "חייא", "בר", "אדא", "מקרי", "דרדקי", "דר\"ל", "הוה", "איפגר", "תלתא", "יומי", "ולא", "אתא", "כי", "אתא", "א\"ל", "אמאי", "איפגרת"]

abbrev missed (day : Nat) := 1 ≤ day ∧ day ≤ 3

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-adda» then decide ((words.drop 0).take 4 = ["רב", "חייא", "בר", "אדא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 1 = ["דר\"ל"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-chiya-b-adda» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 13 = ["רב", "חייא", "בר", "אדא", "מקרי", "דרדקי", "דר\"ל", "הוה", "איפגר", "תלתא", "יומי", "ולא", "אתא"]) ∧
    ((missed d ∧ missed (d+1)) ↔ d = 1 ∨ d = 2) := by
  refine ⟨by decide, ?_⟩
  unfold missed; omega

theorem consequence (a b : Nat) :
    (inPassage «rav-chiya-b-adda» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 5 = ["איפגר", "תלתא", "יומי", "ולא", "אתא"] ∧
     (words.drop 13).take 5 = ["כי", "אתא", "א\"ל", "אמאי", "איפגרת"]) ∧
    (missed a → missed b → a ≤ b + 2) := by
  refine ⟨by decide, ?_⟩
  unfold missed; omega

end Talmud.ThreeMissedTeachingDays
