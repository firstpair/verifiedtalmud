import VerifiedTalmud.Catalog
/-! 35b:4–5. The flag marks a zav at his second sighting. He is not rendered impure by an emission caused by an outside force; a seminal emission still is. Rav Huna says it resembles the water of barley dough and comes from dead flesh, unlike semen; the claim models the stringency stated alongside, that a zav imparts impurity to bedding. -/
namespace Talmud.ZavLenientAndStringent
open Catalog

def paragraph4 : List String := ["אלא", "הכי", "קאמר", "רבי", "יצחק", "אומר", "והלא", "זב", "בכלל", "בעל", "קרי", "היה", "בראייה", "ראשונה", "ולמה", "יצא", "בראייה", "שנייה", "להקל", "עליו", "ולהחמיר", "עליו", "להקל", "עליו", "שאינו", "מטמא", "באונס", "ולהחמיר", "עליו", "שהוא", "עושה", "משכב", "ומושב"]
def paragraph5 : List String := ["אמר", "רב", "הונא", "זוב", "דומה", "למי", "בצק", "של", "שעורים", "זוב", "בא", "מבשר", "המת", "שכבת", "זרע", "בא", "מבשר", "החי", "זוב", "דיהה", "ודומה", "ללובן", "ביצה", "המוזרת", "שכבת", "זרע", "קשורה", "ודומה", "ללובן", "ביצה", "שאינה", "מוזרת"]

def words : List String := paragraph4 ++ paragraph5
abbrev impureByForce (zav : Bool) : Bool := !zav
abbrev impartsBedding (zav : Bool) : Bool := zav

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 35).take 1 = ["הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 22).take 5 = ["להקל", "עליו", "שאינו", "מטמא", "באונס"]) ∧
    (impureByForce true = false ∧ impureByForce false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 36).take 6 = ["זוב", "דומה", "למי", "בצק", "של", "שעורים"]) ∧
    (impartsBedding true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZavLenientAndStringent
