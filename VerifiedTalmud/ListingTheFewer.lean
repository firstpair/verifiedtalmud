import VerifiedTalmud.Catalog
/-! 63b:9–10. Let c and u count the clean and unclean kinds. The verse lists the smaller class. Compare two lengths in any unit. The maxim reported by Rav Huna recommends the shorter. -/
namespace Talmud.ListingTheFewer
open Catalog

def paragraph9 : List String := ["תניא", "רבי", "אומר", "גלוי", "וידוע", "לפני", "מי", "שאמר", "והיה", "העולם", "שבהמה", "טמאה", "מרובה", "מן", "הטהורות", "לפיכך", "מנה", "הכתוב", "בטהורה", "גלוי", "וידוע", "לפני", "מי", "שאמר", "והיה", "העולם", "שעופות", "טהורין", "מרובין", "על", "הטמאין", "לפיכך", "מנה", "הכתוב", "בטמאין"]
def paragraph10 : List String := ["מאי", "קמ\"ל", "כדרב", "הונא", "אמר", "רב", "ואמרי", "לה", "אמר", "רב", "הונא", "אמר", "רב", "משום", "ר'", "מאיר", "לעולם", "ישנה", "אדם", "לתלמידו", "דרך", "קצרה"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["תניא", "רבי", "אומר"]) else
  if p = «rav-huna» then decide ((words.drop 38).take 1 = ["הונא"]) else
  if p = «rav» then decide ((words.drop 39).take 3 = ["אמר", "רב", "ואמרי"]) else
  if p = «rabbi-meir» then decide ((words.drop 50).take 1 = ["מאיר"]) else
  false

theorem textualCase (c u : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 9 = ["שבהמה", "טמאה", "מרובה", "מן", "הטהורות", "לפיכך", "מנה", "הכתוב", "בטהורה"]) ∧
    (c < u → min c u = c ∧ c ≠ u) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 51).take 6 = ["לעולם", "ישנה", "אדם", "לתלמידו", "דרך", "קצרה"]) ∧
    (min a b ≤ a ∧ min a b ≤ b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ListingTheFewer
