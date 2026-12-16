import VerifiedTalmud.CatalogAdditions
/-! 34b:10–11. Count Anat (built by Aḥiman), Alush (Sheshai) and Talbush (Talmai) once each. Hebron lies in Canaan’s land and Zoan in Mizraim’s; Genesis 10:6 lists Kush and Mizraim before Canaan, so Canaan is the younger. The second flag marks building for the younger son first, which a father would not do. -/
namespace Talmud.AhimanBuiltAnat
open Catalog

def paragraph10 : List String := ["ד\"א", "אחימן", "בנה", "ענת", "ששי", "בנה", "אלש", "תלמי", "בנה", "תלבוש", "ילידי", "הענק", "שמעניקין", "חמה", "בקומתן"]
def paragraph11 : List String := ["(במדבר", "יג,", "כב)", "וחברון", "שבע", "שנים", "נבנתה", "[מאי", "נבנתה]", "אילימא", "נבנתה", "ממש", "אפשר", "אדם", "בונה", "בית", "לבנו", "קטן", "קודם", "לבנו", "גדול", "דכתיב", "(בראשית", "י,", "ו)", "ובני", "חם", "כוש", "ומצרים", "וגו'"]

def words : List String := paragraph10 ++ paragraph11
abbrev cities (a s t : Nat) : Nat := a + s + t
abbrev literalReadingHolds (canaanYounger builtForYoungerFirst : Bool) := !(canaanYounger && builtForYoungerFirst)

def inPassage (p : Person) : Bool :=
  if p = «ahiman» then decide ((words.drop 1).take 3 = ["אחימן", "בנה", "ענת"]) else
  if p = «ham» then decide ((words.drop 40).take 2 = ["ובני", "חם"]) else
  if p = «kush» then decide ((words.drop 41).take 3 = ["חם", "כוש", "ומצרים"]) else
  if p = «sheshai-son-of-anak» then decide ((words.drop 4).take 1 = ["ששי"]) else
  if p = «talmai-son-of-anak» then decide ((words.drop 7).take 1 = ["תלמי"]) else
  if p = «anak-of-hebron» then decide ((words.drop 11).take 1 = ["הענק"]) else
  if p = «mizraim-son-of-ham» then decide ((words.drop 43).take 1 = ["ומצרים"]) else
  false

theorem textualCase (a s t : Nat) :
    (inPassage «sheshai-son-of-anak» = true ∧
     inPassage «talmai-son-of-anak» = true ∧
     inPassage «anak-of-hebron» = true ∧
     inPassage «mizraim-son-of-ham» = true ∧
     inPassage «ahiman» = true ∧
     inPassage «ham» = true ∧
     inPassage «kush» = true ∧
     (words.drop 1).take 9 = ["אחימן", "בנה", "ענת", "ששי", "בנה", "אלש", "תלמי", "בנה", "תלבוש"]) ∧
    (a = 1 → s = 1 → t = 1 → cities a s t = 3) := by
  refine ⟨by decide, ?_⟩
  unfold cities
  omega

theorem consequence (b : Bool) :
    (inPassage «sheshai-son-of-anak» = true ∧
     inPassage «talmai-son-of-anak» = true ∧
     inPassage «anak-of-hebron» = true ∧
     inPassage «mizraim-son-of-ham» = true ∧
     inPassage «ahiman» = true ∧
     inPassage «ham» = true ∧
     inPassage «kush» = true ∧
     (words.drop 27).take 9 = ["אפשר", "אדם", "בונה", "בית", "לבנו", "קטן", "קודם", "לבנו", "גדול"]) ∧
    (literalReadingHolds true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AhimanBuiltAnat
