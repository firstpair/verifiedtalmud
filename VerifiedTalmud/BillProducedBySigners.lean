import VerifiedTalmud.Catalog
/-! 17a:6–7. The flags record whether two witnesses attest that it was signed in their presence and whether the bill is produced by the signatories themselves. Produced by the signatories, it is valid even without that declaration. The same definition. The Rabbis invalidate only because the bill is not produced by both, so had it been they would validate; Rabbi Yehuda validates in any case. -/
namespace Talmud.BillProducedBySigners
open Catalog

def paragraph6 : List String := ["זימנין", "אשכחיה", "דיתיב", "וקאמר", "דאפילו", "גט", "יוצא", "מתחת", "ידי", "עדי", "חתימה", "כשר", "אלמא", "קסבר", "שנים", "שהביאו", "גט", "ממ\"ה", "אין", "צריכין", "שיאמרו", "בפנינו", "נכתב", "ובפנינו", "נחתם"]
def paragraph7 : List String := ["אמר", "ליה", "רבי", "אסי", "אלא", "מעתה", "רישא", "דקתני", "שנים", "אומרים", "בפנינו", "נכתב", "ואחד", "אומר", "בפני", "נחתם", "פסול", "ורבי", "יהודה", "מכשיר", "טעמא", "דאין", "הגט", "יוצא", "מתחת", "ידי", "שניהם", "הא", "גט", "יוצא", "מתחת", "ידי", "שניהם", "מכשרי", "רבנן"]

def words : List String := paragraph6 ++ paragraph7
abbrev rabbisValidate (twoSawSigning producedBySigners : Bool) := twoSawSigning || producedBySigners

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 27).take 2 = ["רבי", "אסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 42).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 8 = ["דאפילו", "גט", "יוצא", "מתחת", "ידי", "עדי", "חתימה", "כשר"]) ∧
    (rabbisValidate t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 7 = ["טעמא", "דאין", "הגט", "יוצא", "מתחת", "ידי", "שניהם"]) ∧
    (rabbisValidate false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BillProducedBySigners
