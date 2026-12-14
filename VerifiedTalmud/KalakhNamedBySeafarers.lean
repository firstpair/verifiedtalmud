import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20b:8. The second flag marks a material that seafarers call kulkha. Shmuel learned the name by asking all the seafarers, so whatever carries that name is the forbidden kalakh. Gloss 1 is kulkha; gloss 2 is gushkera. The paragraph sets the two glosses side by side. -/
namespace Talmud.KalakhNamedBySeafarers
open Catalog

def words : List String := ["ולא", "בכלך:", "אמר", "שמואל", "שאלתינהו", "לכל", "נחותי", "ימא", "ואמרי", "(לה)", "כולכא", "שמיה", "רב", "יצחק", "בר", "זעירא", "אמר", "גושקרא"]

abbrev forbiddenWick (isKalakh calledKulkha : Bool) := isKalakh || calledKulkha
abbrev gloss (p : Person) : Nat := if p = «shmuel-(amora)» then 1 else if p = «rav-yitzhak-b-zeira» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 3 = ["אמר", "שמואל", "שאלתינהו"]) else
  if p = «rav-yitzhak-b-zeira» then decide ((words.drop 12).take 5 = ["רב", "יצחק", "בר", "זעירא", "אמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yitzhak-b-zeira» = true ∧
     (words.drop 4).take 4 = ["שאלתינהו", "לכל", "נחותי", "ימא"] ∧
     (words.drop 10).take 2 = ["כולכא", "שמיה"]) ∧
    (forbiddenWick false c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yitzhak-b-zeira» = true ∧
     (words.drop 12).take 6 = ["רב", "יצחק", "בר", "זעירא", "אמר", "גושקרא"]) ∧
    (gloss «shmuel-(amora)» = 1 ∧ gloss «rav-yitzhak-b-zeira» = 2 ∧ gloss «shmuel-(amora)» ≠ gloss «rav-yitzhak-b-zeira») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KalakhNamedBySeafarers
