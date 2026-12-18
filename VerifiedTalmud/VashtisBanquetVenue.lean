import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12a:19. Compare the two noun phrases following the description of the women’s banquet. Read the explicit dual reference as applying to both hosts in the aligned account. Only Vashti is named in the quoted verse fragment. -/
namespace Talmud.VashtisBanquetVenue
open Catalog

def words : List String := ["(שם,", "ט)", "גם", "ושתי", "המלכה", "עשתה", "משתה", "נשים", "בית", "המלכות", "בית", "הנשים", "מיבעי", "ליה", "אמר", "רבא", "שניהן", "לדבר", "עבירה", "נתכוונו", "היינו", "דאמרי", "אינשי", "איהו", "בקרי", "ואתתיה"]

abbrev venue := (words.drop 8).take 2
abbrev expectedVenue := (words.drop 10).take 2

def inPassage (p : Person) : Bool :=
  if p = «vashti» then decide ((words.drop 3).take 2 = ["ושתי", "המלכה"]) else
  if p = «rava» then decide ((words.drop 14).take 2 = ["אמר", "רבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ahasuerus» then decide ((words.drop 16).take 1 = ["שניהן"]) else
  false

theorem textualCase  :
    (participant «ahasuerus» = true) ∧
    ((inPassage «vashti» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["גם", "ושתי", "המלכה", "עשתה", "משתה", "נשים", "בית", "המלכות"] ∧
     (words.drop 10).take 4 = ["בית", "הנשים", "מיבעי", "ליה"]) ∧
    (venue = ["בית","המלכות"] ∧ expectedVenue = ["בית","הנשים"])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «ahasuerus» = true) ∧
    ((inPassage «vashti» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 6 = ["אמר", "רבא", "שניהן", "לדבר", "עבירה", "נתכוונו"]) ∧
    ((words.drop 16).take 4 = ["שניהן","לדבר","עבירה","נתכוונו"])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VashtisBanquetVenue
