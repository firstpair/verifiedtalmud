import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30b:1. The preceding dialogue and aligned English identify David as the student. In this episode the Angel of Death cannot prevail during uninterrupted recitation. Index the final moment by the interruption. The stair gives way and David falls silent. In the story’s timeline the first silent moment is the terminal one. This describes David’s story only. -/
namespace Talmud.TheStairAndDavidsSilence
open Catalog

def words : List String := ["כל", "יומא", "דשבתא", "הוה", "יתיב", "וגריס", "כולי", "יומא", "ההוא", "יומא", "דבעי", "למינח", "נפשיה", "קם", "מלאך", "המות", "קמיה", "ולא", "יכיל", "ליה", "דלא", "הוה", "פסק", "פומיה", "מגירסא", "אמר", "מאי", "אעביד", "ליה", "הוה", "ליה", "בוסתנא", "אחורי", "ביתיה", "אתא", "מלאך", "המות", "סליק", "ובחיש", "באילני", "נפק", "למיחזי", "הוה", "סליק", "בדרגא", "איפחית", "דרגא", "מתותיה", "אישתיק", "ונח", "נפשיה"]

abbrev speaking838 (breakAt moment : Nat) := moment < breakAt
abbrev death838 (breakAt moment : Nat) := moment = breakAt

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 3).take 3 = ["הוה", "יתיב", "וגריס"]) else
  if p = «angel-of-death» then decide ((words.drop 14).take 2 = ["מלאך", "המות"]) else
  false

theorem textualCase (stop t : Nat) :
    (inPassage «king-david» = true ∧
     inPassage «angel-of-death» = true ∧
     (words.drop 13).take 12 = ["קם", "מלאך", "המות", "קמיה", "ולא", "יכיל", "ליה", "דלא", "הוה", "פסק", "פומיה", "מגירסא"]) ∧
    (speaking838 stop t → ¬ death838 stop t) := by
  refine ⟨by decide, ?_⟩
  unfold speaking838 death838
  omega

theorem consequence (stop t : Nat) :
    (inPassage «king-david» = true ∧
     inPassage «angel-of-death» = true ∧
     (words.drop 45).take 6 = ["איפחית", "דרגא", "מתותיה", "אישתיק", "ונח", "נפשיה"]) ∧
    (death838 stop t ↔ (¬ speaking838 stop t ∧ ∀ earlier, earlier < t → speaking838 stop earlier)) := by
  refine ⟨by decide, ?_⟩
  unfold death838 speaking838
  constructor
  · intro h
    subst t
    exact ⟨Nat.lt_irrefl _, fun _ h => h⟩
  · rintro ⟨h, prev⟩
    by_cases hlt : stop < t
    · exact False.elim (Nat.lt_irrefl stop (prev stop hlt))
    · omega

end Talmud.TheStairAndDavidsSilence
