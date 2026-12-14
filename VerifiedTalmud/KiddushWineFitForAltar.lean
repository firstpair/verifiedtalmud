import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 97a:12–13. The flag records that the wine is valid for a libation. Rabbi Ḥiyya’s teaching makes such wine valid on the altar after the fact, whether or not it is the first choice. The passage concludes that it is therefore fit for kiddush from the outset. -/
namespace Talmud.KiddushWineFitForAltar
open Catalog

def paragraph12 : List String := ["אמר", "רב", "זוטרא", "בר", "טוביה", "אמר", "רב", "אין", "אומרים", "קידוש", "היום", "אלא", "על", "היין", "הראוי", "לינסך", "על", "גבי", "המזבח"]
def paragraph13 : List String := ["למעוטי", "מאי", "אילימא", "למעוטי", "יין", "מגתו", "והא", "תאני", "ר'", "חייא", "יין", "מגתו", "לא", "יביא", "ואם", "הביא", "כשר", "וכיון", "דאם", "הביא", "כשר", "אנן", "אפילו", "לכתחלה", "נמי"]

def words : List String := paragraph12 ++ paragraph13
abbrev kiddush (validOnAltar : Bool) := validOnAltar
abbrev altarValid (_firstChoice : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-zutra-b-tuviah» then decide ((words.drop 2).take 3 = ["זוטרא", "בר", "טוביה"]) else
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "אין"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 28).take 1 = ["חייא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 7).take 12 = ["אין", "אומרים", "קידוש", "היום", "אלא", "על", "היין", "הראוי", "לינסך", "על", "גבי", "המזבח"]) ∧
    (kiddush v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 29).take 7 = ["יין", "מגתו", "לא", "יביא", "ואם", "הביא", "כשר"]) ∧
    (kiddush (altarValid c) = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.KiddushWineFitForAltar
