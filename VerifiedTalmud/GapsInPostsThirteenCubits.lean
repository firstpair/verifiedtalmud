import VerifiedTalmud.Catalog
/-! 19b:1–3. The flag marks Rabbi Yehuda’s view; the other view, given in the mishna as Rabbi Meir’s, allows gaps of ten cubits. Gap widths are whole cubits here. Measured in tenths of a cubit, the gap must exceed thirteen cubits and fall short of fourteen; thirteen and a third cubits, about 133 tenths, qualifies. -/
namespace Talmud.GapsInPostsThirteenCubits
open Catalog

def paragraph1 : List String := ["שהן", "כעשר", "דברי", "ר\"מ", "ר'", "יהודה", "אומר", "כשלש", "עשרה", "אמה", "וכארבע", "עשרה", "אמה"]
def paragraph2 : List String := ["כעשר", "הא", "עשר", "הויין", "משום", "דבעי", "למיתנא", "סיפא", "כשלש", "עשרה"]
def paragraph3 : List String := ["כשלש", "עשרה", "טפי", "הויין", "משום", "דבעי", "למתני", "כארבע", "עשרה", "וכארבע", "עשרה", "הא", "לא", "הויא", "אמר", "רב", "פפא", "יתירות", "על", "שלש", "עשרה", "ואינן", "מגיעות", "לארבע", "עשרה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev gapAllowed (yehuda : Bool) (cubits : Nat) : Bool := decide (cubits ≤ (if yehuda then 13 else 10))
abbrev pappaRange (tenths : Nat) : Bool := decide (130 < tenths ∧ tenths < 140)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 4 = ["ר'", "יהודה", "אומר", "כשלש"]) else
  if p = «rav-pappa» then decide ((words.drop 37).take 4 = ["אמר", "רב", "פפא", "יתירות"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["שהן", "כעשר", "דברי"]) ∧
    (gapAllowed false 10 = true ∧ gapAllowed false 11 = false ∧ gapAllowed true 13 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 40).take 8 = ["יתירות", "על", "שלש", "עשרה", "ואינן", "מגיעות", "לארבע", "עשרה"]) ∧
    (pappaRange 133 = true ∧ pappaRange 130 = false ∧ pappaRange 140 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GapsInPostsThirteenCubits
