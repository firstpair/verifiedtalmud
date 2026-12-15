import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19a:11. Mar Zutra son of Rav Mari tells Ravina that it stands to reason the case is of a pregnant animal. Ravina is left unnamed: the catalog does not settle which Ravina is meant. The flag marks the baraita’s wording “it and its offspring”. The baraita says “it and its offspring”, so it speaks of an animal designated while pregnant, whose offspring shares its sanctity. The flags mark pregnancy and designation. -/
namespace Talmud.PregnantAnimalAndItsOffspring
open Catalog

def words : List String := ["אמר", "ליה", "מר", "זוטרא", "בריה", "דרב", "מרי", "לרבינא", "הכי", "נמי", "מסתברא", "דבבהמה", "מעוברת", "עסקינן", "מדקתני", "היא", "וולדותיה", "שמע", "מיניה"]

abbrev pregnantCase (p : Person) (heAndOffspring : Bool) : Bool := decide (p = «mar-zutra-b-rav-mari») && heAndOffspring
abbrev offspringShares (pregnant designated : Bool) : Bool := pregnant && designated

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-mari» then decide ((words.drop 2).take 5 = ["מר", "זוטרא", "בריה", "דרב", "מרי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 0).take 11 = ["אמר", "ליה", "מר", "זוטרא", "בריה", "דרב", "מרי", "לרבינא", "הכי", "נמי", "מסתברא"]) ∧
    (pregnantCase «mar-zutra-b-rav-mari» w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 11).take 6 = ["דבבהמה", "מעוברת", "עסקינן", "מדקתני", "היא", "וולדותיה"]) ∧
    (offspringShares (pregnantCase «mar-zutra-b-rav-mari» w) true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.PregnantAnimalAndItsOffspring
