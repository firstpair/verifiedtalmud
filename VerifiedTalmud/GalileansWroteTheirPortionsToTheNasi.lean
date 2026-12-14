import VerifiedTalmud.Catalog
/-! 48a:2–3. The first flag marks writing the portion to the Nasi, the second Rabbi Yehuda’s view. For Rabbi Yehuda a gift to the Nasi needs no conferral of possession; the Rabbis require it either way. Rav Sheshet reads it as giving a remedy: they write their portions to the Nasi; whether a further conferral is needed is the dispute. -/
namespace Talmud.GalileansWroteTheirPortionsToTheNasi
open Catalog

def paragraph2 : List String := ["ר'", "יהודה", "אומר", "אחד", "כותב", "לנשיא", "ואחד", "כותב", "להדיוט", "מה", "בין", "כותב", "לנשיא", "לכותב", "להדיוט", "שהכותב", "לנשיא", "אין", "צריך", "לזכות", "להדיוט", "צריך", "לזכות", "וחכמים", "אומרים", "אחד", "זה", "ואחד", "זה", "צריכין", "לזכות", "לא", "דברו", "בנשיא", "אלא", "בהוה", "רבי", "יהודה", "אומר", "אין", "אנשי", "גליל", "צריכין", "לכתוב", "שכבר", "כתבו", "אבותיהן", "על", "ידיהן:"]
def paragraph3 : List String := ["גמ׳", "אמאי", "מיתסר", "אמר", "רב", "ששת", "הכי", "קתני", "ומה", "תקנתן", "יכתבו", "חלקן", "לנשיא"]

def words : List String := paragraph2 ++ paragraph3
abbrev needsConferral (toNasi yehudaView : Bool) := !(toNasi && yehudaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 4 = ["ר'", "יהודה", "אומר", "אחד"]) else
  if p = «rav-sheshet» then decide ((words.drop 52).take 4 = ["אמר", "רב", "ששת", "הכי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 15).take 5 = ["שהכותב", "לנשיא", "אין", "צריך", "לזכות"]) ∧
    (needsConferral true true = false ∧ needsConferral true false = true ∧ needsConferral false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 57).take 5 = ["ומה", "תקנתן", "יכתבו", "חלקן", "לנשיא"]) ∧
    (needsConferral false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.GalileansWroteTheirPortionsToTheNasi
