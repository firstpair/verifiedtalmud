import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 87a:5. The second flag marks the breast and thigh of offerings. Derivation 1 is “of what is set apart from the holy things”; derivation 2 is “of the bread” and not all bread. Rav Ḥisda and Rav Naḥman report them. -/
namespace Talmud.ReturnsToTerumaNotBreast
open Catalog

def words : List String := ["תנו", "רבנן", "כשהיא", "חוזרת", "חוזרת", "לתרומה", "ואינה", "חוזרת", "לחזה", "ושוק", "אמר", "רב", "חסדא", "אמר", "רבינא", "בר", "שילא", "מאי", "קרא", "(ויקרא", "כב,", "יב)", "היא", "בתרומת", "הקדשים", "לא", "תאכל", "במורם", "מן", "הקדשים", "לא", "תאכל", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "מלחם", "ולא", "כל", "לחם", "פרט", "לחזה", "ושוק"]

abbrev mayEat (returnedToFather breastAndThigh : Bool) := returnedToFather && !breastAndThigh
abbrev derivation (p : Person) : Nat := if p = «ravina-b-sheila» then 1 else if p = «rabbah-b-avuha» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 10).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «ravina-b-sheila» then decide ((words.drop 14).take 3 = ["רבינא", "בר", "שילא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 32).take 3 = ["רב", "נחמן", "אמר"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 35).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «ravina-b-sheila» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 4).take 6 = ["חוזרת", "לתרומה", "ואינה", "חוזרת", "לחזה", "ושוק"]) ∧
    (mayEat true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «ravina-b-sheila» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 38).take 4 = ["מלחם", "ולא", "כל", "לחם"]) ∧
    (derivation «ravina-b-sheila» ≠ derivation «rabbah-b-avuha» ∧ derivation «rabbah-b-avuha» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReturnsToTerumaNotBreast
