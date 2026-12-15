import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 56b:12. Read the possessive prefix on Rami’s name with “sister” and the final preposition with Avya. The woman herself is unnamed. It ends with the husband’s name. The loss and the consultation with Rav Yosef come on Ketubot 57a:1. -/
namespace Talmud.AvyaAndTheSisterOfRami
open Catalog

def words : List String := ["אחתיה", "דרמי", "בר", "חמא", "הות", "נסיבא", "לרב", "אויא"]

abbrev brother := «rami-b-hama»
abbrev husband := «rav-avya»
abbrev relation := (words.drop 4).take 2

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["דרמי", "בר", "חמא"]) else
  if p = «rav-avya» then decide ((words.drop 6).take 2 = ["לרב", "אויא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-avya» = true ∧
     (words.drop 0).take 8 = ["אחתיה", "דרמי", "בר", "חמא", "הות", "נסיבא", "לרב", "אויא"]) ∧
    (brother ≠ husband ∧ words.head? = some "אחתיה" ∧ relation = ["הות","נסיבא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-avya» = true ∧
     (words.drop 4).take 4 = ["הות", "נסיבא", "לרב", "אויא"]) ∧
    (words.drop 6 = ["לרב","אויא"] ∧ (brother,husband).swap = («rav-avya»,«rami-b-hama»)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AvyaAndTheSisterOfRami
