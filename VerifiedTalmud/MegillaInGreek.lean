import VerifiedTalmud.Catalog
/-! 18a:15–16. The flags mark a scroll written in Greek and a reading in Greek. Rav and Shmuel limit the foreign tongue of the Mishna to Greek. If the scroll is written in Hebrew, a Greek reading is like reading by heart. It must be written in Greek. -/
namespace Talmud.MegillaInGreek
open Catalog

def paragraph15 : List String := ["אבל", "קורין", "אותה", "ללועזות", "בלעז", "וכו':", "והא", "אמרת", "קראה", "בכל", "לשון", "לא", "יצא", "רב", "ושמואל", "דאמרי", "תרוייהו", "בלעז", "יווני"]
def paragraph16 : List String := ["היכי", "דמי", "אילימא", "דכתיבה", "אשורית", "וקרי", "לה", "יוונית", "היינו", "על", "פה", "א\"ר", "אחא", "א\"ר", "אלעזר", "שכתובה", "בלעז", "יוונית"]

def words : List String := paragraph15 ++ paragraph16
abbrev fulfilled (writtenGreek readGreek : Bool) := writtenGreek == readGreek

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 13).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 1 = ["ושמואל"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 6 = ["רב", "ושמואל", "דאמרי", "תרוייהו", "בלעז", "יווני"]) ∧
    (fulfilled false false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 3 = ["שכתובה", "בלעז", "יוונית"]) ∧
    (fulfilled w true = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MegillaInGreek
