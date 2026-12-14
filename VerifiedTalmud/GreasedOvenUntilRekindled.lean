import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30b:1. It is forbidden only until the oven is kindled again. The Gemara concludes that Rava bar Ahilai is refuted. -/
namespace Talmud.GreasedOvenUntilRekindled
open Catalog

def words : List String := ["אין", "טשין", "את", "התנור", "באליה", "ואם", "טש", "כל", "הפת", "כולה", "אסורה", "עד", "שיסיק", "את", "התנור", "הא", "הוסק", "התנור", "מיהא", "שרי", "תיובתא", "דרבא", "בר", "אהילאי", "תיובתא"]

abbrev breadForbidden (ovenGreased rekindled : Bool) := ovenGreased && !rekindled
abbrev refuted (rulingForbidsForever teachingPermitsAfterKindling : Bool) := rulingForbidsForever && teachingPermitsAfterKindling

def inPassage (p : Person) : Bool :=
  if p = «rava-b-ahilai» then decide ((words.drop 21).take 3 = ["דרבא", "בר", "אהילאי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava-b-ahilai» = true ∧
     (words.drop 5).take 10 = ["ואם", "טש", "כל", "הפת", "כולה", "אסורה", "עד", "שיסיק", "את", "התנור"]) ∧
    (breadForbidden true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava-b-ahilai» = true ∧
     (words.drop 15).take 10 = ["הא", "הוסק", "התנור", "מיהא", "שרי", "תיובתא", "דרבא", "בר", "אהילאי", "תיובתא"]) ∧
    (refuted true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.GreasedOvenUntilRekindled
