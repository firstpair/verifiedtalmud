import VerifiedTalmud.Catalog
/-! 46a:12. Count simultaneous distinct obligations. For the anonymous rule take one general blessing for a nonempty batch. Rabbi Yehuda assigns each its own blessing. Count the excess of separate blessings over general ones. Combining two nonempty batches raises this excess by exactly one. -/
namespace Talmud.JudahBlessingPartitions
open Catalog

def words : List String := ["ת\"ר", "היו", "לפניו", "מצות", "הרבה", "אומר", "ברוך", "אשר", "קדשנו", "במצותיו", "וצונו", "על", "המצות", "רבי", "יהודה", "אומר", "מברך", "על", "כל", "אחת", "ואחת", "בפני", "עצמה", "א\"ר", "זירא", "ואיתימא", "רבי", "חנינא", "בר", "פפא", "הלכתא", "כרבי", "יהודה", "ואמר", "רבי", "זירא", "ואיתימא", "רבי", "חנינא", "בר", "פפא", "מ\"ט", "דרבי", "יהודה", "דכתיב", "(תהלים", "סח,", "כ)", "ברוך", "ה'", "יום", "יום", "וכי", "ביום", "מברכין", "אותו", "ובלילה", "אין", "מברכין", "אותו", "אלא", "בא", "לומר", "לך", "בכל", "יום", "ויום", "תן", "לו", "מעין", "ברכותיו", "הכא", "נמי", "בכל", "דבר", "ודבר", "תן", "לו", "מעין", "ברכותיו"]

def combined (n : Nat) := if n = 0 then 0 else 1
def individual (p : Person) (n : Nat) := if p = «rabbi-yehudah-b-ilai» then n else combined n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 1 = ["יהודה"]) else
  if p = «rav-zera» then decide ((words.drop 24).take 1 = ["זירא"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 27).take 1 = ["חנינא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 13).take 10 = ["רבי", "יהודה", "אומר", "מברך", "על", "כל", "אחת", "ואחת", "בפני", "עצמה"]) ∧
    (combined n < individual «rabbi-yehudah-b-ilai» n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [individual, combined] <;> split <;> omega

theorem consequence (m n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 73).take 7 = ["בכל", "דבר", "ודבר", "תן", "לו", "מעין", "ברכותיו"]) ∧
    (0 < m → 0 < n → individual «rabbi-yehudah-b-ilai» (m+n) - combined (m+n) = (individual «rabbi-yehudah-b-ilai» m - combined m) + (individual «rabbi-yehudah-b-ilai» n - combined n) + 1) := by
  refine ⟨by decide, ?_⟩
  intro a b
  simp [individual, combined, Nat.ne_of_gt a, Nat.ne_of_gt b] <;> omega

end Talmud.JudahBlessingPartitions
