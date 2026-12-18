import VerifiedTalmud.Catalog
/-! 26b:11–12. Measure down from the top with the heart above the navel. Joel supplies an allusion only. At the limit one must stop extending the same tear. For a fresh tear after spacing or turning, track the current orientation of the former bottom edge. The High Priest has a special bottom practice. The comparison tests location alone. -/
namespace Talmud.WhereToStartTheNextRent
open Catalog

def paragraph11 : List String := ["עד", "היכן", "קורע", "עד", "טיבורו", "ויש", "אומרים", "עד", "לבו", "אע\"פ", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "שנאמר", "(יואל", "ב,", "יג)", "וקרעו", "לבבכם", "ואל", "בגדיכם"]
def paragraph12 : List String := ["הגיע", "לטיבורו", "מרחיק", "שלש", "אצבעות", "וקורע", "נתמלא", "מלפניו", "מחזירו", "לאחוריו", "נתמלא", "מלמעלה", "הופכו", "מלמטה", "והקורע", "מלמטה", "ומן", "הצדדין", "לא", "יצא", "אלא", "שכהן", "גדול", "פורם", "מלמטה"]

def words : List String := paragraph11 ++ paragraph12
abbrev extend1464 (short : Bool) (depth heart navel : Nat) := depth < (if short then heart else navel)
abbrev edge1464 (top bottom high : Bool) := top || (bottom && high)

def inPassage (p : Person) : Bool :=
  if p = «yoel» then decide ((words.drop 16).take 1 = ["(יואל"]) else
  false

theorem textualCase (d h n : Nat) :
    (inPassage «yoel» = true ∧
     (words.drop 3).take 6 = ["עד", "טיבורו", "ויש", "אומרים", "עד", "לבו"] ∧
     (words.drop 13).take 10 = ["זכר", "לדבר", "שנאמר", "(יואל", "ב,", "יג)", "וקרעו", "לבבכם", "ואל", "בגדיכם"]) ∧
    (h < n → ((extend1464 false d h n ∧ ¬extend1464 true d h n) ↔ h ≤ d ∧ d < n)) := by
  refine ⟨by decide, ?_⟩
  simp [extend1464] <;> omega

theorem consequence (t : Bool) :
    (inPassage «yoel» = true ∧
     (words.drop 23).take 6 = ["הגיע", "לטיבורו", "מרחיק", "שלש", "אצבעות", "וקורע"] ∧
     (words.drop 33).take 4 = ["נתמלא", "מלמעלה", "הופכו", "מלמטה"] ∧
     (words.drop 43).take 5 = ["אלא", "שכהן", "גדול", "פורם", "מלמטה"]) ∧
    (edge1464 t (!t) false ≠ edge1464 t (!t) true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhereToStartTheNextRent
