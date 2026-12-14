import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28b:22. The flags say the part used is the leaves and that people eat it. Glasswort itself is not eaten, so the statement must mean its leaves. Rav Ḥilkiya bar Toviya is taken as the catalog’s Hilqiah b. Tobi. Rav Yeḥiel says a handful. The flag says the leaves are used. -/
namespace Talmud.GlasswortLeavesForAnEruv
open Catalog

def words : List String := ["אמר", "רב", "חלקיה", "בר", "טוביה", "מערבין", "בקליא", "בקליא", "ס\"ד", "אלא", "בירקא", "דקליא", "וכמה", "אמר", "רב", "יחיאל", "כמלא", "היד"]

abbrev eruvFit (leaves peopleEatIt : Bool) : Bool := leaves && peopleEatIt

def inPassage (p : Person) : Bool :=
  if p = «hilqiah-b-tobi» then decide ((words.drop 0).take 5 = ["אמר", "רב", "חלקיה", "בר", "טוביה"]) else
  if p = «rav-yehiel» then decide ((words.drop 13).take 3 = ["אמר", "רב", "יחיאל"]) else
  false

theorem textualCase  :
    (inPassage «hilqiah-b-tobi» = true ∧
     inPassage «rav-yehiel» = true ∧
     (words.drop 7).take 5 = ["בקליא", "ס\"ד", "אלא", "בירקא", "דקליא"]) ∧
    (eruvFit true true = true ∧ eruvFit false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «hilqiah-b-tobi» = true ∧
     inPassage «rav-yehiel» = true ∧
     (words.drop 12).take 6 = ["וכמה", "אמר", "רב", "יחיאל", "כמלא", "היד"]) ∧
    (eruvFit l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.GlasswortLeavesForAnEruv
