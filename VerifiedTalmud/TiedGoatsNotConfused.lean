import VerifiedTalmud.Catalog
/-! 41b:11–13. A strip on one goat tells the pair apart. A goat without any strip is not marked off from other animals. This is the inference of the Gemara from Rav Yosef’s baraita that the word about tying applies to the slaughtered goat as well. -/
namespace Talmud.TiedGoatsNotConfused
open Catalog

def paragraph11 : List String := ["גמ׳", "איבעיא", "להו", "ולנשחט", "אקשירה", "קאי", "או", "אהעמדה", "קאי"]
def paragraph12 : List String := ["ת\"ש", "דתני", "רב", "יוסף", "קשר", "לשון", "של", "זהורית", "בראש", "שעיר", "המשתלח", "והעמידו", "כנגד", "בית", "שילוחו", "ולנשחט", "כנגד", "בית", "שחיטתו", "שלא", "יתערב", "זה", "בזה", "ולא", "יתערב", "באחרים"]
def paragraph13 : List String := ["אי", "אמרת", "בשלמא", "אקשירה", "קאי", "שפיר", "אלא", "אי", "אמרת", "אהעמדה", "קאי", "נהי", "דבחבריה", "לא", "מיערב", "דהאי", "קטיר", "ביה", "והאי", "לא", "קטיר", "ביה", "באחריני", "מיהת", "מיערב", "אלא", "לאו", "שמע", "מינה", "אקשירה", "קאי", "שמע", "מינה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev distinct (tiedA tiedB : Bool) := tiedA != tiedB
abbrev fromOthers (tied : Bool) := tied

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 12).take 1 = ["יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 28).take 7 = ["שלא", "יתערב", "זה", "בזה", "ולא", "יתערב", "באחרים"]) ∧
    (distinct true false = true ∧ fromOthers false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 57).take 3 = ["באחריני", "מיהת", "מיערב"]) ∧
    ((fromOthers a = true ∧ fromOthers b = true) ↔ (a && b) = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TiedGoatsNotConfused
