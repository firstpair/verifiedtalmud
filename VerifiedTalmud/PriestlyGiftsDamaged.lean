import VerifiedTalmud.Catalog
/-! 130b:1–2. The flag records that it would bring non-sacred meat into the Temple courtyard. The flags record damaging the priestly gifts and eating them. -/
namespace Talmud.PriestlyGiftsDamaged
open Catalog

def paragraph1 : List String := ["אי", "אגואי", "קא", "מעייל", "חולין", "לעזרה", "הלכך", "לא", "אפשר"]
def paragraph2 : List String := ["אלא", "זה", "למה", "לי", "לכדרב", "חסדא", "דאמר", "רב", "חסדא", "המזיק", "מתנות", "כהונה", "או", "שאכלן", "פטור", "מלשלם"]

def words : List String := paragraph1 ++ paragraph2
abbrev possible (bringsInside : Bool) := !bringsInside
abbrev exempt (damaged ate : Bool) := damaged || ate

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 14).take 1 = ["חסדא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 2).take 7 = ["קא", "מעייל", "חולין", "לעזרה", "הלכך", "לא", "אפשר"]) ∧
    (possible i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (d e : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 18).take 7 = ["המזיק", "מתנות", "כהונה", "או", "שאכלן", "פטור", "מלשלם"]) ∧
    (exempt d e = true ↔ d = true ∨ e = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> decide

end Talmud.PriestlyGiftsDamaged
