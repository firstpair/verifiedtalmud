import VerifiedTalmud.Catalog
/-! 13a:6–7. Compare including the day of the seasonal turning with excluding it from a count. For a twenty-day threshold, only a base count of nineteen changes classification. This does not equate the reference dates of the two teachers. On a common scale a single disputed day cannot by itself turn sixteen days into twenty. At least three more days are required after granting that day. -/
namespace Talmud.YoseAndTheDayOfTheSeason
open Catalog

def paragraph6 : List String := ["אמר", "מר", "רבי", "יהודה", "אומר", "שתי", "ידות", "בחודש", "עשרים", "יום", "רבי", "יוסי", "אומר", "מחשבין", "ששה", "עשר", "יום", "לפני", "הפסח", "מעברין", "היינו", "רבי", "יהודה"]
def paragraph7 : List String := ["יום", "תקופה", "גומר", "ויום", "תקופה", "מתחיל", "איכא", "בינייהו"]

def words : List String := paragraph6 ++ paragraph7
def passes (incl : Bool) (days limit : Nat) := limit ≤ days + incl.toNat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 23).take 8 = ["יום", "תקופה", "גומר", "ויום", "תקופה", "מתחיל", "איכא", "בינייהו"] ∧
     (words.drop 8).take 2 = ["עשרים", "יום"]) ∧
    ((passes true n 20 ∧ ¬ passes false n 20) ↔ n = 19) := by
  refine ⟨by decide, ?_⟩
  simp [passes]; omega

theorem consequence (k : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 5).take 5 = ["שתי", "ידות", "בחודש", "עשרים", "יום"] ∧
     (words.drop 13).take 4 = ["מחשבין", "ששה", "עשר", "יום"] ∧
     (words.drop 23).take 6 = ["יום", "תקופה", "גומר", "ויום", "תקופה", "מתחיל"]) ∧
    (passes true (16+k) 20 ↔ 3 ≤ k) := by
  refine ⟨by decide, ?_⟩
  simp [passes]; omega

end Talmud.YoseAndTheDayOfTheSeason
