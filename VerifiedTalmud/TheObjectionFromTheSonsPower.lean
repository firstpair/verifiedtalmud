import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 48a:16. Rav Natan bar Hoshaya objects from the baraita continued on 48b. The second field allows the son to rely on testimony of nonpayment without swearing. The oath flag denotes the oath appropriate to each claimant. Both have a route when that oath is taken in this proposed reading. -/
namespace Talmud.TheObjectionFromTheSonsPower
open Catalog

def words : List String := ["מתיב", "רב", "נתן", "בר", "הושעיא", "יפה", "כח", "הבן", "מכח", "האב"]

abbrev rights209 (oath testimony : Bool) := (oath, oath || testimony)

def inPassage (p : Person) : Bool :=
  if p = «rav-natan-b-oshaya» then decide ((words.drop 1).take 4 = ["רב", "נתן", "בר", "הושעיא"]) else
  false

theorem textualCase (o t : Bool) :
    (inPassage «rav-natan-b-oshaya» = true ∧
     (words.drop 0).take 10 = ["מתיב", "רב", "נתן", "בר", "הושעיא", "יפה", "כח", "הבן", "מכח", "האב"]) ∧
    (rights209 o t = (false,true) ↔ o = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-natan-b-oshaya» = true ∧
     (words.drop 5).take 5 = ["יפה", "כח", "הבן", "מכח", "האב"]) ∧
    (rights209 true t = (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheObjectionFromTheSonsPower
