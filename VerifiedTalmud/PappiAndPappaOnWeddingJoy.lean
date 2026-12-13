import VerifiedTalmud.Catalog
/-! 8a:12. For a meal explicitly associated with the wedding, take the twelve months reported by Rav Pappi as an upper bound. At any point within it the remaining full months are exactly the unused part of the twelve. Rav Pappa’s special preparations make a difference only before the ordinary signal of barley in the vessel. This models the two explanations for beginning the blessing. -/
namespace Talmud.PappiAndPappaOnWeddingJoy
open Catalog

def words : List String := ["וכי", "א\"ל", "מחמת", "הלולא", "עד", "אימת", "אמר", "רב", "פפי", "משמיה", "דרבא", "עד", "תריסר", "ירחי", "שתא", "ומעיקרא", "מאימת", "אמר", "רב", "פפא", "מכי", "רמו", "שערי", "באסינתא", "איני", "והא", "רב", "פפא", "איעסק", "לאבא", "מר", "בריה", "ובריך", "משעת", "אירוסין", "שאני", "רב", "פפא", "דהוה", "טריח", "ליה"]

def start (prepared special : Bool) := prepared || special

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 7).take 2 = ["רב", "פפי"]) else
  if p = «rava» then decide ((words.drop 10).take 1 = ["דרבא"]) else
  if p = «rav-pappa» then decide ((words.drop 18).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (m n : Nat) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 6).take 9 = ["אמר", "רב", "פפי", "משמיה", "דרבא", "עד", "תריסר", "ירחי", "שתא"]) ∧
    (m ≤ 12 → (m+n ≤ 12 ↔ n ≤ 12-m)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p x : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 20).take 4 = ["מכי", "רמו", "שערי", "באסינתא"] ∧
     (words.drop 35).take 6 = ["שאני", "רב", "פפא", "דהוה", "טריח", "ליה"]) ∧
    (start p x ≠ p ↔ p = false ∧ x = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases x <;> decide

end Talmud.PappiAndPappaOnWeddingJoy
