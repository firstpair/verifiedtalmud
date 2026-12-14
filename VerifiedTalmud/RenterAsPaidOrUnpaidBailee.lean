import VerifiedTalmud.Catalog
/-! 95b:3–5. Views: 0 Rabbi Meir, 1 Rabbi Yehuda; result 1 is a paid bailee, 0 an unpaid one. The flag is Rabba bar Avuha’s reversed version. Usually Rabbi Yehuda treats a renter as a paid bailee and Rabbi Meir as an unpaid one. He reverses the attributions: Rabbi Meir says a renter pays like a paid bailee, Rabbi Yehuda like an unpaid bailee. -/
namespace Talmud.RenterAsPaidOrUnpaidBailee
open Catalog

def paragraph3 : List String := ["סברוה", "הא", "מני", "ר'", "יהודה", "היא", "דאמר", "שוכר", "כשומר", "שכר", "דמי", "והא", "האי", "תנא", "קתני", "מילתא", "דאתיא", "מדרשא", "ואילו", "שומר", "חנם", "לא", "קתני"]
def paragraph4 : List String := ["הא", "מני", "ר\"מ", "היא", "דאמר", "שוכר", "כשומר", "חנם", "דמי", "ותנא", "שומר", "חנם", "והוא", "הדין", "לשומר", "שכר"]
def paragraph5 : List String := ["איבעית", "אימא", "כדמחליף", "רבה", "בר", "אבוה", "ותני", "שוכר", "כיצד", "משלם", "ר'", "מאיר", "אומר", "כשומר", "שכר", "ר'", "יהודה", "אומר", "כשומר", "חנם"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev renterAs (view : Nat) (reversed : Bool) : Nat := if (view = 1) != reversed then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 41).take 4 = ["כדמחליף", "רבה", "בר", "אבוה"]) else
  if p = «rabbi-meir» then decide ((words.drop 49).take 4 = ["ר'", "מאיר", "אומר", "כשומר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 54).take 4 = ["ר'", "יהודה", "אומר", "כשומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["שוכר", "כשומר", "שכר", "דמי"]) ∧
    (renterAs 1 false = 1 ∧ renterAs 0 false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 49).take 10 = ["ר'", "מאיר", "אומר", "כשומר", "שכר", "ר'", "יהודה", "אומר", "כשומר", "חנם"]) ∧
    (renterAs 0 true = 1 ∧ renterAs 1 true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RenterAsPaidOrUnpaidBailee
