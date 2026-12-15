import VerifiedTalmud.Catalog
/-! 59b:10. Compare the rejected objection with the ruling on consent in a delayed betrothal. Effective means the betrothal has already taken effect. Use the aligned time qualification and hold the words of withdrawal fixed. -/
namespace Talmud.RetractionBeforeBetrothalTakesEffect
open Catalog

def words : List String := ["והילכתא", "כוותיה", "דר\"י", "ואפילו", "בקמייתא", "ואע\"ג", "דאיכא", "למימר", "שאני", "נתינת", "מעות", "ליד", "אשה", "דכמעשה", "דמי", "אפילו", "הכי", "אתי", "דיבור", "ומבטל", "דיבור"]

abbrev cancels (treatMoneyAsAct paid effective : Bool) := !effective && !(treatMoneyAsAct && paid)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["דר\"י"]) else
  false

theorem textualCase (p e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 7 = ["שאני", "נתינת", "מעות", "ליד", "אשה", "דכמעשה", "דמי"] ∧
     (words.drop 15).take 6 = ["אפילו", "הכי", "אתי", "דיבור", "ומבטל", "דיבור"]) ∧
    (cancels true p e ≠ cancels false p e ↔ p = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["והילכתא", "כוותיה", "דר\"י", "ואפילו", "בקמייתא"]) ∧
    (cancels false true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RetractionBeforeBetrothalTakesEffect
