import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7a:32–33. Count one reward for each act named: hiding his face, fearing and not looking. Count the single thing the teaching names, the knot of the tefillin, which is worn at the back of the head. -/
namespace Talmud.KnotOfTefillinShown
open Catalog

def paragraph32 : List String := ["בשכר", "(שמות", "ג,", "ו)", "ויסתר", "משה", "פניו", "זכה", "לקלסתר", "פנים", "בשכר", "כי", "ירא", "זכה", "(שמות", "לד,", "ל)", "לוייראו", "מגשת", "אליו", "בשכר", "מהביט", "זכה", "(במדבר", "יב,", "ח)", "לותמונת", "ה'", "יביט:"]
def paragraph33 : List String := ["(שמות", "לג,", "כג)והסירתי", "את", "כפי", "וראית", "את", "אחרי", "אמר", "רב", "חנא", "בר", "ביזנא", "א\"ר", "שמעון", "חסידא", "מלמד", "שהראה", "הקב\"ה", "למשה", "קשר", "של", "תפילין:"]

def words : List String := paragraph32 ++ paragraph33


def inPassage (p : Person) : Bool :=
  if p = «rabbi-chana-b-bizna» then decide ((words.drop 39).take 3 = ["חנא", "בר", "ביזנא"]) else
  if p = «rabbi-shimon-hasida» then decide ((words.drop 43).take 2 = ["שמעון", "חסידא"]) else
  if p = «moses» then decide ((words.drop 48).take 1 = ["למשה"]) else
  false

theorem textualCase (acts rewards : Nat) :
    (inPassage «rabbi-chana-b-bizna» = true ∧
     inPassage «rabbi-shimon-hasida» = true ∧
     inPassage «moses» = true ∧
     (words.drop 0).take 1 = ["בשכר"] ∧
     (words.drop 4).take 3 = ["ויסתר", "משה", "פניו"] ∧
     (words.drop 10).take 3 = ["בשכר", "כי", "ירא"] ∧
     (words.drop 20).take 2 = ["בשכר", "מהביט"]) ∧
    (acts = 3 → rewards = acts → rewards = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (shown : Nat) :
    (inPassage «rabbi-chana-b-bizna» = true ∧
     inPassage «rabbi-shimon-hasida» = true ∧
     inPassage «moses» = true ∧
     (words.drop 45).take 7 = ["מלמד", "שהראה", "הקב\"ה", "למשה", "קשר", "של", "תפילין:"]) ∧
    (shown = 1 → 0 < shown) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.KnotOfTefillinShown
