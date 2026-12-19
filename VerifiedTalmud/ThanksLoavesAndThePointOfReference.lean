import VerifiedTalmud.Catalog
/-! 12a:8. Aaron’s portion does not bind here. Suppose the contrast really concerns thanks loaves set aside only after sprinkling. Then binding would favor reference to their original status. The continuation suggests a different contrast involving the chamber, or separation already at kneading. Model the evidence supplied by the thanks-loaf comparison alone. Either change removes its distinguishing force. -/
namespace Talmud.ThanksLoavesAndThePointOfReference
open Catalog

def words : List String := ["אמר", "רבינא", "תא", "שמע", "כחלת", "אהרן", "וכתרומתו", "מותר", "הא", "כתרומת", "לחמי", "תודה", "אסור"]

def context12ap8 : List String := ["אמר", "רבינא", "תא", "שמע", "כחלת", "אהרן", "וכתרומתו", "מותר", "הא", "כתרומת", "לחמי", "תודה", "אסור"]
def context12bp1 : List String := ["והא", "תרומת", "לחמי", "תודה", "לאחר", "זריקת", "דמים", "היא"]
def context12bp2 : List String := ["אימא", "כתרומת", "הלשכה", "אסור"]
def context12bp4 : List String := ["ואי", "בעית", "אימא", "תרומת", "לחמי", "תודה", "נמי", "קודם", "זריקת", "דמים", "הוא", "כגון", "דאפרשינהו", "בלישה"]
def binding (thanks early initial : Bool) := thanks && (early || initial)
def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context12ap8.drop 0).take 2 = ["אמר", "רבינא"]) else
  if p = «aaron» then decide ((context12ap8.drop 5).take 1 = ["אהרן"]) else
  false

theorem textualCase (initial : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 4).take 4 = ["כחלת", "אהרן", "וכתרומתו", "מותר"] ∧
     (words.drop 8).take 5 = ["הא", "כתרומת", "לחמי", "תודה", "אסור"]) ∧
    (((context12bp1.drop 1).take 7 = ["תרומת", "לחמי", "תודה", "לאחר", "זריקת", "דמים", "היא"]) ∧ (binding true false initial = true ↔ initial = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases initial <;> decide

theorem consequence (thanks early : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 8).take 5 = ["הא", "כתרומת", "לחמי", "תודה", "אסור"]) ∧
    (((context12bp2.drop 0).take 4 = ["אימא", "כתרומת", "הלשכה", "אסור"] ∧ (context12bp4.drop 11).take 3 = ["כגון", "דאפרשינהו", "בלישה"]) ∧ (binding thanks early true ≠ binding thanks early false ↔ thanks = true ∧ early = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases thanks <;> cases early <;> decide

end Talmud.ThanksLoavesAndThePointOfReference
