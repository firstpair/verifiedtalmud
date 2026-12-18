import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 27a:7. The numbers are months. Yehuda and Ḥizkiyya, the sons of Rabbi Ḥiyya. -/
namespace Talmud.TwinsThreeMonthsApart
open Catalog

def words : List String := ["א\"ר", "אבין", "בר", "רב", "אדא", "אמר", "רב", "מנחם", "איש", "כפר", "שערים", "ואמרי", "לה", "בית", "שערים", "מעשה", "ונשתהה", "ולד", "אחד", "אחר", "חבירו", "ג'", "חדשים", "והרי", "הם", "יושבים", "לפנינו", "בבית", "המדרש", "ומאן", "נינהו", "יהודה", "וחזקיה", "בני", "רבי", "חייא"]

def twin (p : Person) : Bool := decide (p = «yehudah-b-hiyya») || decide (p = «hizkiyah-b-hiyya»)

def inPassage (p : Person) : Bool :=
  if p = «ravin-b-rav-adda» then decide ((words.drop 1).take 4 = ["אבין", "בר", "רב", "אדא"]) else
  if p = «yehudah-b-hiyya» then decide ((words.drop 31).take 3 = ["יהודה", "וחזקיה", "בני"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 32).take 4 = ["וחזקיה", "בני", "רבי", "חייא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 33).take 3 = ["בני", "רבי", "חייא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-menahem-of-kefar-shearim» then decide ((words.drop 6).take 5 = ["רב", "מנחם", "איש", "כפר", "שערים"]) else
  false

theorem textualCase (first second : Nat) :
    (participant «rav-menahem-of-kefar-shearim» = true) ∧
    ((inPassage «ravin-b-rav-adda» = true ∧
     inPassage «yehudah-b-hiyya» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 16).take 7 = ["ונשתהה", "ולד", "אחד", "אחר", "חבירו", "ג'", "חדשים"]) ∧
    (second = first + 3 → second - first = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (participant «rav-menahem-of-kefar-shearim» = true) ∧
    ((inPassage «ravin-b-rav-adda» = true ∧
     inPassage «yehudah-b-hiyya» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 29).take 7 = ["ומאן", "נינהו", "יהודה", "וחזקיה", "בני", "רבי", "חייא"]) ∧
    (twin «yehudah-b-hiyya» = true ∧ twin «hizkiyah-b-hiyya» = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwinsThreeMonthsApart
