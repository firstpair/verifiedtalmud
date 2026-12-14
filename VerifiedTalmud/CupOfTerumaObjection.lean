import VerifiedTalmud.Catalog
/-! 16b:10. The flag records whether a widow may eat teruma. This is Rav Pappa’s objection to the first explanation, whose author is left unlinked because of namesakes. The cup would mark a virgin only if eligibility for teruma separated her from a widow. -/
namespace Talmud.CupOfTerumaObjection
open Catalog

def words : List String := ["העבירו", "לפניה", "כוס", "של", "בשורה:", "מאי", "כוס", "של", "בשורה", "אמר", "רב", "אדא", "בר", "אהבה", "כוס", "יין", "של", "תרומה", "מעבירין", "לפניה", "כלומר", "ראויה", "היתה", "זו", "לאכול", "בתרומה", "מתקיף", "לה", "רב", "פפא", "אטו", "אלמנה", "מי", "לא", "אכלה", "בתרומה", "אלא", "אמר", "רב", "פפא", "זו", "ראשית", "כתרומה", "ראשית"]

abbrev distinguishes (widowEats : Bool) := !widowEats

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 29).take 1 = ["פפא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 30).take 6 = ["אטו", "אלמנה", "מי", "לא", "אכלה", "בתרומה"]) ∧
    (distinguishes true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 14).take 6 = ["כוס", "יין", "של", "תרומה", "מעבירין", "לפניה"]) ∧
    (distinguishes w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CupOfTerumaObjection
