import VerifiedTalmud.Catalog
/-! 20b:4–6. Fix consumption as beneficial and count a loss only for retained ownership under Rami’s treatment of abandoned fruit. Track the extra expense argument only. The fourth side completes the benefit and extra fencing constitutes loss. -/
namespace Talmud.AbandonedFruitAndExtraFencing
open Catalog

def paragraph4 : List String := ["ורמי", "בר", "חמא", "סתם", "פירות", "ברשות", "הרבים", "אפקורי", "מפקר", "להו"]
def paragraph5 : List String := ["תנן", "המקיף", "חבירו", "משלש", "רוחותיו", "וגדר", "את", "הראשונה", "ואת", "השניה", "ואת", "השלישית", "אין", "מחייבין", "אותו", "הא", "רביעית", "מחייבין", "אותו"]
def paragraph6 : List String := ["ש\"מ", "זה", "נהנה", "וזה", "לא", "חסר", "חייב", "שאני", "התם", "דאמר", "ליה", "את", "גרמת", "לי", "הקיפא", "יתירא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev pureBenefit (benefit loss : Bool) := benefit && !loss
abbrev enclosure (sides : Nat) (extra : Bool) := decide (4 ≤ sides) && extra

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 3 = ["ורמי", "בר", "חמא"]) else
  false

theorem textualCase (abandoned : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 0).take 10 = ["ורמי", "בר", "חמא", "סתם", "פירות", "ברשות", "הרבים", "אפקורי", "מפקר", "להו"]) ∧
    (pureBenefit true (!abandoned) = abandoned) := by
  refine ⟨by decide, ?_⟩
  cases abandoned <;> decide

theorem consequence (e : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 15).take 10 = ["וגדר", "את", "הראשונה", "ואת", "השניה", "ואת", "השלישית", "אין", "מחייבין", "אותו"] ∧
     (words.drop 40).take 5 = ["את", "גרמת", "לי", "הקיפא", "יתירא"]) ∧
    (enclosure 3 e = false ∧ (enclosure 4 e = true ↔ pureBenefit true e = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AbandonedFruitAndExtraFencing
