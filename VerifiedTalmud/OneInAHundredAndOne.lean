import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 69a:1–2. Rav Hillel cites Rav Kahana’s prohibition to Rav Ashi. The answer distinguishes the disintegrated mouse from an intact one. The passage gives no ordinal for Rav Kahana. Ravina proposes the analogy of one part of teruma in one hundred ordinary parts. Rav Taḥlifa bar Giza objects from spices that retain flavor. The sum tests the proposal only. Follow the catalog convention for unqualified Ravina. -/
namespace Talmud.OneInAHundredAndOne
open Catalog

def paragraph1 : List String := ["נפל", "לגו", "חלא", "מאי", "א\"ל", "רב", "הילל", "לרב", "אשי", "הוה", "עובדא", "בי", "רב", "כהנא", "ואסר", "רב", "כהנא", "א\"ל", "ההוא", "אימרטוטי", "אימרטט"]
def paragraph2 : List String := ["רבינא", "סבר", "לשעורי", "במאה", "וחד", "אמר", "לא", "גרע", "מתרומה", "דתנן", "תרומה", "עולה", "באחד", "ומאה", "א\"ל", "רב", "תחליפא", "בר", "גיזא", "לרבינא", "דלמא", "כתבלין", "של", "תרומה", "בקדירה", "דמי", "דלא", "בטיל", "טעמייהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev precedent (shreddedThere shreddedHere : Bool) := shreddedThere == shreddedHere

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 7).take 3 = ["לרב", "אשי", "הוה"]) else
  if p = «rav-hillel» then decide ((words.drop 5).take 2 = ["רב", "הילל"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 12).take 2 = ["רב", "כהנא"]) else
  if p = «ravina-(i)» then decide ((words.drop 21).take 1 = ["רבינא"]) else
  if p = «rav-tahlifa-b-giza» then decide ((words.drop 36).take 4 = ["רב", "תחליפא", "בר", "גיזא"]) else
  false

theorem textualCase  :
    (inPassage «rav-hillel» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 18).take 3 = ["ההוא", "אימרטוטי", "אימרטט"]) ∧
    (precedent true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t h : Nat) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-tahlifa-b-giza» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 31).take 4 = ["תרומה", "עולה", "באחד", "ומאה"]) ∧
    (t = 1 → h = 100 → t + h = 101) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OneInAHundredAndOne
