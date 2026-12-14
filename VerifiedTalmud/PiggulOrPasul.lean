import VerifiedTalmud.Catalog
/-! 17a:13–14. A true flag marks the wording that speaks of piggul. The dispute over that case leads to the correction. A true flag marks the two similar legal terms. The other pair of phrases is not treated as confusable. -/
namespace Talmud.PiggulOrPasul
open Catalog

def paragraph13 : List String := ["תני", "תנא", "קמיה", "דרב", "יצחק", "בר", "אבא", "הקטיר", "קומץ", "לאכול", "שירים", "לדברי", "הכל", "פגול", "והא", "מיפלג", "פליגי", "אלא", "אימא", "לדברי", "הכל", "פסול"]
def paragraph14 : List String := ["ולימא", "ה\"ז", "פגול", "ור\"מ", "היא", "תנא", "דברי", "הכל", "אתניוה", "פיגול", "בפסול", "מיחלף", "ליה", "הרי", "זה", "בדברי", "הכל", "לא", "מיחלף", "ליה:"]

def words : List String := paragraph13 ++ paragraph14
abbrev confusable (label : Bool) := label

theorem textualCase (w : Bool) :
    ((words.drop 11).take 3 = ["לדברי", "הכל", "פגול"] ∧
     (words.drop 17).take 5 = ["אלא", "אימא", "לדברי", "הכל", "פסול"]) ∧
    (confusable w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 31).take 4 = ["פיגול", "בפסול", "מיחלף", "ליה"] ∧
     (words.drop 35).take 7 = ["הרי", "זה", "בדברי", "הכל", "לא", "מיחלף", "ליה:"]) ∧
    (confusable a ≠ confusable b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PiggulOrPasul
