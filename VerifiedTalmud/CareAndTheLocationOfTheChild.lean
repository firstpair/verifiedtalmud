import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 73b:1–3. Rava bar Rav Huna introduces a sign of care at 73a:18. Compare the subsequent location cases independently. Use true for classification as a foundling and a for animal access. For the thicket the classification follows proximity. For the synagogue proximity and regular attendance together exclude it. -/
namespace Talmud.CareAndTheLocationOfTheChild
open Catalog

def paragraph1 : List String := ["אין", "בו", "משום", "אסופי", "משלטי", "הדמיה", "אין", "בו", "משום", "אסופי", "שייף", "משחא", "ומלא", "כוחלא", "רמי", "חומרי", "תלי", "פיתקא", "ותלי", "קמיעא", "אין", "בו", "משום", "אסופי"]
def paragraph2 : List String := ["תלי", "בדיקלי", "אי", "מטיא", "ליה", "חיה", "יש", "בו", "משום", "אסופי", "אם", "לאו", "אין", "בו", "משום", "אסופי"]
def paragraph3 : List String := ["זרדתא", "סמיכא", "למתא", "יש", "בו", "משום", "אסופי", "ואם", "לאו", "אין", "בו", "משום", "אסופי", "בי", "כנישתא", "סמיכתא", "למתא", "ושכיחי", "ביה", "רבים", "אין", "בו", "משום", "אסופי", "ואם", "לאו", "יש", "בו", "משום", "אסופי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context73ap18 : List String := ["אמר", "רבא", "בר", "רב", "הונא", "מצאו", "מהול"]
abbrev synagogue1962 (near frequented : Bool) := !(near && frequented)
def inPassage (p : Person) : Bool :=
  if p = «rava-b-rav-huna» then decide ((context73ap18.drop 1).take 4 = ["רבא", "בר", "רב", "הונא"]) else
  false

theorem textualCase (a n f : Bool) :
    (inPassage «rava-b-rav-huna» = true ∧
     (words.drop 4).take 6 = ["משלטי", "הדמיה", "אין", "בו", "משום", "אסופי"] ∧
     (words.drop 26).take 8 = ["אי", "מטיא", "ליה", "חיה", "יש", "בו", "משום", "אסופי"] ∧
     (words.drop 57).take 7 = ["ושכיחי", "ביה", "רבים", "אין", "בו", "משום", "אסופי"]) ∧
    (a = synagogue1962 n f ↔ (a = false ↔ n = true ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases n <;> cases f <;> decide

theorem consequence (n f : Bool) :
    (inPassage «rava-b-rav-huna» = true ∧
     (words.drop 40).take 7 = ["זרדתא", "סמיכא", "למתא", "יש", "בו", "משום", "אסופי"] ∧
     (words.drop 53).take 7 = ["בי", "כנישתא", "סמיכתא", "למתא", "ושכיחי", "ביה", "רבים"]) ∧
    (n ≠ synagogue1962 n f ↔ n = false ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases f <;> decide

end Talmud.CareAndTheLocationOfTheChild
