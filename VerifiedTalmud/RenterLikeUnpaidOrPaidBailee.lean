import VerifiedTalmud.Catalog
/-! 57b:10–11. Like an unpaid bailee; Rabbi Yehuda treats him like a paid one. He reverses the views: the first flag marks Rabbi Meir, the second the reversed version. -/
namespace Talmud.RenterLikeUnpaidOrPaidBailee
open Catalog

def paragraph10 : List String := ["אמרי", "מי", "סברת", "כר\"י", "דאמר", "שוכר", "כנושא", "שכר", "דמי", "דלמא", "כר\"מ", "ס\"ל", "דאמר", "שוכר", "כשומר", "חנם", "דמי"]
def paragraph11 : List String := ["איבעית", "אימא", "כדמחליף", "רבה", "בר", "אבוה", "ותני", "שוכר", "כיצד", "משלם", "ר\"מ", "אומר", "כשומר", "שכר", "ר\"י", "אומר", "כשומר", "חנם"]

def words : List String := paragraph10 ++ paragraph11
abbrev likeUnpaid (meirView reversedVersion : Bool) : Bool := meirView != reversedVersion

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 1 = ["כר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 31).take 1 = ["ר\"י"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 20).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 9).take 8 = ["דלמא", "כר\"מ", "ס\"ל", "דאמר", "שוכר", "כשומר", "חנם", "דמי"]) ∧
    (likeUnpaid true false = true ∧ likeUnpaid false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 24).take 11 = ["שוכר", "כיצד", "משלם", "ר\"מ", "אומר", "כשומר", "שכר", "ר\"י", "אומר", "כשומר", "חנם"]) ∧
    (likeUnpaid m true = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RenterLikeUnpaidOrPaidBailee
