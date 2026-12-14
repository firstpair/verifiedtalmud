import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 46b:1. The first flag marks that the status of a vessel applies; the second that going out with the item is forbidden. Ulla’s reason makes the second flag irrelevant. The first flag marks that vessel status explains the rings, the second that it applies here too. Rav Naḥman bar Yitzḥak’s thanks that Rava did not embarrass Rav Avya follow from the same reason. Rav Avya (רב אויא) is the catalog’s rav-avya. -/
namespace Talmud.RingsWithVesselStatus
open Catalog

def words : List String := ["השירים", "והנזמים", "והטבעות", "הרי", "הן", "ככל", "הכלים", "הנטלים", "בחצר", "ואמר", "עולא", "מה", "טעם", "הואיל", "ואיכא", "תורת", "כלי", "עליה", "הכא", "נמי", "הואיל", "ואיכא", "תורת", "כלי", "עליה", "א\"ר", "נחמן", "בר", "יצחק", "בריך", "רחמנא", "דלא", "כסיפיה", "רבא", "לרב", "אויא"]

abbrev movableInCourtyard (vesselStatus barredFromPublic : Bool) := vesselStatus || (vesselStatus && barredFromPublic)
abbrev sameReason (ringsByVessel lampByVessel : Bool) := ringsByVessel && lampByVessel

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 9).take 4 = ["ואמר", "עולא", "מה", "טעם"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 26).take 5 = ["נחמן", "בר", "יצחק", "בריך", "רחמנא"]) else
  if p = «rava» then decide ((words.drop 31).take 3 = ["דלא", "כסיפיה", "רבא"]) else
  if p = «rav-avya» then decide ((words.drop 34).take 2 = ["לרב", "אויא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-avya» = true ∧
     (words.drop 3).take 6 = ["הרי", "הן", "ככל", "הכלים", "הנטלים", "בחצר"]) ∧
    (movableInCourtyard true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (l : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-avya» = true ∧
     (words.drop 18).take 7 = ["הכא", "נמי", "הואיל", "ואיכא", "תורת", "כלי", "עליה"]) ∧
    (sameReason true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RingsWithVesselStatus
