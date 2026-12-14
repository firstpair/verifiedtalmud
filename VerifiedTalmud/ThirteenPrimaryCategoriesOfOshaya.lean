import VerifiedTalmud.Catalog
/-! 4b:5–7. He lists four bailees, five indemnities for injury (damage, pain, healing, loss of time, shame) and the four categories of the mishna. He is named “Rav Oshaya” here and “Rabbi Oshaya” in the following paragraph; both are taken as the catalog’s Rabbi Oshaya. The Gemara asks why the mishna does not teach the bailees and the indemnities, that is, the categories other than its own four. -/
namespace Talmud.ThirteenPrimaryCategoriesOfOshaya
open Catalog

def paragraph5 : List String := ["תני", "רב", "אושעיא", "שלשה", "עשר", "אבות", "נזיקין", "שומר", "חנם", "והשואל", "נושא", "שכר", "והשוכר", "נזק", "צער", "וריפוי", "שבת", "ובושת", "וארבעה", "דמתני'", "הא", "תליסר"]
def paragraph6 : List String := ["ותנא", "דידן", "מ\"ט", "לא", "תני", "הני", "בשלמא", "לשמואל", "בנזקי", "ממון", "קמיירי", "בנזקי", "גופו", "לא", "קמיירי", "אלא", "לרב", "ליתני", "תנא", "אדם", "וכל", "מילי", "דאדם"]
def paragraph7 : List String := ["ולר'", "אושעיא", "נמי", "הא", "תני", "ליה", "אדם", "תרי", "גווני", "אדם", "תנא", "אדם", "דאזיק", "אדם", "ותנא", "אדם", "דאזיק", "שור"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev categories (bailees indemnities mishnah : Nat) : Nat := bailees + indemnities + mishnah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 45).take 3 = ["ולר'", "אושעיא", "נמי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 0).take 7 = ["תני", "רב", "אושעיא", "שלשה", "עשר", "אבות", "נזיקין"]) ∧
    (categories 4 5 4 = 13) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 22).take 6 = ["ותנא", "דידן", "מ\"ט", "לא", "תני", "הני"]) ∧
    (categories 4 5 4 - 4 = 9 ∧ categories 4 5 0 = 9) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirteenPrimaryCategoriesOfOshaya
