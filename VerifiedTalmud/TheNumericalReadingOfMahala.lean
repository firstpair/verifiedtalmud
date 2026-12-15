import VerifiedTalmud.Catalog
/-! 107b:6. Use standard numerical values in the order mem, het, lamed, he. This checks the textual calculation alone. Fix the first three values and solve for the last in the numerical explanation. -/
namespace Talmud.TheNumericalReadingOfMahala
open Catalog

def words : List String := ["ר'", "אלעזר", "אמר", "זו", "מרה", "תניא", "נמי", "הכי", "מחלה", "זו", "מרה", "ולמה", "נקרא", "שמה", "מחלה", "שהיא", "מחלה", "כל", "גופו", "של", "אדם", "דבר", "אחר", "מחלה", "ששמונים", "ושלשה", "חלאים", "תלוין", "במרה", "וכולן", "פת", "שחרית", "במלח", "וקיתון", "של", "מים", "מבטלתן"]

abbrev mahala := [40, 8, 30, 5]
abbrev initial := [40, 8, 30]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 3 = ["מחלה", "זו", "מרה"] ∧
     (words.drop 23).take 6 = ["מחלה", "ששמונים", "ושלשה", "חלאים", "תלוין", "במרה"]) ∧
    (mahala.sum = 83) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 21).take 8 = ["דבר", "אחר", "מחלה", "ששמונים", "ושלשה", "חלאים", "תלוין", "במרה"]) ∧
    (initial.sum + n = 83 ↔ n = 5) := by
  refine ⟨by decide, ?_⟩
  change 78 + n = 83 ↔ n = 5
  omega

end Talmud.TheNumericalReadingOfMahala
