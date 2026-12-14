import VerifiedTalmud.Catalog
/-! 17a:5. Invalid unless two attest the signing; the first flag marks Rabbi Yehuda’s view, the second two witnesses to the signing. Rabbi Yehuda declares it valid. -/
namespace Talmud.TwoWritingOneSigning
open Catalog

def words : List String := ["אלמא", "קסבר", "שנים", "שהביאו", "גט", "ממדינת", "הים", "צריכין", "שיאמרו", "בפנינו", "נכתב", "ובפנינו", "נחתם", "אמר", "ליה", "רבי", "אסי", "אלא", "מעתה", "רישא", "דקתני", "שנים", "אומרים", "בפנינו", "נכתב", "ואחד", "אומר", "בפני", "נחתם", "פסול", "ור'", "יהודה", "מכשיר", "ואפילו", "גט", "יוצא", "מתחת", "ידי", "שניהם", "פסלי", "רבנן", "אמר", "ליה", "אין"]

abbrev valid (yehudaView twoForSigning : Bool) := yehudaView || twoForSigning

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 16).take 3 = ["אסי", "אלא", "מעתה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 31).take 2 = ["יהודה", "מכשיר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 9 = ["שנים", "אומרים", "בפנינו", "נכתב", "ואחד", "אומר", "בפני", "נחתם", "פסול"]) ∧
    (valid false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 3 = ["ור'", "יהודה", "מכשיר"]) ∧
    (valid true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoWritingOneSigning
