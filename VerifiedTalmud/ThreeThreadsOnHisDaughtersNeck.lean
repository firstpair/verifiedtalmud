import VerifiedTalmud.Catalog
/-! 64a:2–3. The number counts threads. A poor man braids three threads and hangs them on his daughter’s neck; three is taken as the smallest usable braid. The flags mark spun and woven material. Like sackcloth, whatever is spun and woven is included, so ropes are not. -/
namespace Talmud.ThreeThreadsOnHisDaughtersNeck
open Catalog

def paragraph2 : List String := ["מוסף", "שק", "על", "הבגד", "שטמא", "משום", "אריג:", "אטו", "בגד", "לאו", "אריג", "הוא", "הכי", "קאמר", "מוסף", "שק", "על", "הבגד", "אף", "על", "פי", "שאינו", "אריג", "טמא", "למאי", "חזי", "אמר", "רבי", "יוחנן", "שכן", "עני", "קולע", "שלש", "נימין", "ותולה", "בצואר", "בתו"]
def paragraph3 : List String := ["תנו", "רבנן", "(ויקרא", "יא,", "לב)", "שק", "אין", "לי", "אלא", "שק", "מניין", "לרבות", "את", "הקילקלי", "ואת", "החבק", "ת\"ל", "או", "שק", "יכול", "שאני", "מרבה", "את", "החבלים", "ואת", "המשיחות", "ת\"ל", "שק", "מה", "שק", "טווי", "ואריג", "אף", "כל", "טווי", "ואריג"]

def words : List String := paragraph2 ++ paragraph3
abbrev usableStrip (threads : Nat) : Bool := decide (3 ≤ threads)
abbrev likeSack (spun woven : Bool) : Bool := spun && woven

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 4 = ["אמר", "רבי", "יוחנן", "שכן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 6 = ["קולע", "שלש", "נימין", "ותולה", "בצואר", "בתו"]) ∧
    (usableStrip 3 = true ∧ usableStrip 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 65).take 8 = ["מה", "שק", "טווי", "ואריג", "אף", "כל", "טווי", "ואריג"]) ∧
    (likeSack true true = true ∧ likeSack true false = false ∧ likeSack false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ThreeThreadsOnHisDaughtersNeck
