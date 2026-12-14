import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 141b:21–22. The first flag marks lifting the birds, the second acquisition by a cloth. Shmuel told him to knock on the nest so they rise and he acquires them. A cloth would serve on a weekday; on a Festival it is not available, so lifting is needed. -/
namespace Talmud.FledglingsOfLeviBarSimon
open Catalog

def paragraph21 : List String := ["לוי", "בר", "סימון", "אקני", "פירות", "שובכו", "לרב", "יהודה", "אתא", "לקמיה", "דשמואל", "א\"ל", "זיל", "טרוף", "אקן", "דליתגבהו", "וקנינהו"]
def paragraph22 : List String := ["למאי", "אי", "למקנא", "לקנינהו", "ליה", "בסודר", "אי", "ביום", "טוב"]

def words : List String := paragraph21 ++ paragraph22
abbrev acquires (lifted byCloth : Bool) := lifted || byCloth
abbrev clothAvailable (festival : Bool) := !festival

def inPassage (p : Person) : Bool :=
  if p = «levi-b-simon» then decide ((words.drop 0).take 3 = ["לוי", "בר", "סימון"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 2 = ["לרב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["דשמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «levi-b-simon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 5 = ["זיל", "טרוף", "אקן", "דליתגבהו", "וקנינהו"]) ∧
    (acquires true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «levi-b-simon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 3 = ["לקנינהו", "ליה", "בסודר"]) ∧
    (clothAvailable true = false ∧ acquires false (clothAvailable false) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FledglingsOfLeviBarSimon
