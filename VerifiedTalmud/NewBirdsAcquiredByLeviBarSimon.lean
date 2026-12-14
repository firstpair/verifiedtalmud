import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 142a:1. The flags mark that Levi bar Simon had acquired the birds and that he then transfers them by a kerchief. The young were new and he had not acquired them himself, so he could not yet pass them on. Banging on the nest makes the mothers rise; Levi bar Simon acquires the young and then transfers them by a kerchief. Both steps are needed. -/
namespace Talmud.NewBirdsAcquiredByLeviBarSimon
open Catalog

def words : List String := ["בעומד", "ואומר", "זה", "וזה", "אני", "נוטל", "סגיא", "הנהו", "פירי", "חדתי", "הוו", "דלוי", "בר", "סימון", "גופיה", "לא", "הוה", "קני", "להו", "והכי", "קאמר", "ליה", "זיל", "וטריף", "אקן", "דליתגבהו", "וניקנינהו", "לוי", "בר", "סימון", "והדר", "ליקנינהו", "ניהלך", "בסודר:"]

abbrev canTransfer (ownerAcquired kerchief : Bool) : Bool := ownerAcquired && kerchief

def inPassage (p : Person) : Bool :=
  if p = «levi-b-simon» then decide ((words.drop 11).take 3 = ["דלוי", "בר", "סימון"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «levi-b-simon» = true ∧
     (words.drop 14).take 5 = ["גופיה", "לא", "הוה", "קני", "להו"]) ∧
    (canTransfer false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (o k : Bool) :
    (inPassage «levi-b-simon» = true ∧
     (words.drop 26).take 7 = ["וניקנינהו", "לוי", "בר", "סימון", "והדר", "ליקנינהו", "ניהלך"]) ∧
    (canTransfer o k = true ↔ o = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases k <;> decide

end Talmud.NewBirdsAcquiredByLeviBarSimon
