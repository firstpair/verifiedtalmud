import VerifiedTalmud.Catalog
/-! 54b:1. A field defined by boundaries is acquired up to the boundaries; otherwise only a furrow. With boundary 100 and furrow 10, the results differ. As far as the ox driver goes and returns: the furrow counts the way out and the way back. -/
namespace Talmud.HoeStrikeAndTheOxDriver
open Catalog

def words : List String := ["ושאינה", "מסויימת", "במצריה", "עד", "כמה", "אמר", "רב", "פפא", "כדאזיל", "תיירא", "דשורי", "והדר"]

abbrev acquired (defined : Bool) (boundary furrow : Nat) : Nat := if defined then boundary else furrow
abbrev furrowLength (out back : Nat) : Nat := out + back

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 6).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 5 = ["ושאינה", "מסויימת", "במצריה", "עד", "כמה"]) ∧
    (acquired true 100 10 = 100 ∧ acquired false 100 10 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 8).take 4 = ["כדאזיל", "תיירא", "דשורי", "והדר"]) ∧
    (a = b → furrowLength a b = 2 * a) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  simp only [furrowLength]
  omega

end Talmud.HoeStrikeAndTheOxDriver
