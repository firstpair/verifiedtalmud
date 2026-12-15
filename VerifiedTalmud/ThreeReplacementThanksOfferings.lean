import VerifiedTalmud.Catalog
/-! 80b:3. The numbers are the animal used for atonement and the animal asked about, in the order they were set aside. Rava: the second, a replacement for the first, needs no bread. Rava: the third, set aside as a replacement for the second, is an offering in its own right and requires bread. -/
namespace Talmud.ThreeReplacementThanksOfferings
open Catalog

def words : List String := ["ואמר", "רבא", "הפריש", "תודתו", "ואבדה", "וחזר", "והפריש", "אחרת", "תחתיה", "ואבדה", "וחזר", "והפריש", "אחרת", "תחתיה", "ונמצאו", "הראשונות", "והרי", "שלשתן", "עומדות", "נתכפר", "בראשונה", "שניה", "אינה", "טעונה", "לחם", "שלישית", "טעונה", "לחם"]

abbrev breadNeeded (atonedWith animal : Nat) : Bool := decide (animal = atonedWith) || decide (animal = atonedWith + 2)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 19).take 6 = ["נתכפר", "בראשונה", "שניה", "אינה", "טעונה", "לחם"]) ∧
    (breadNeeded 1 2 = false ∧ breadNeeded 1 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 25).take 3 = ["שלישית", "טעונה", "לחם"]) ∧
    (breadNeeded 1 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeReplacementThanksOfferings
