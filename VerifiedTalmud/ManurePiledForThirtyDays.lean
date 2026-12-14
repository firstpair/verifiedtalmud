import VerifiedTalmud.Catalog
/-! 30a:22–23. During the season for taking out manure one may pile it for thirty days so that it is crushed underfoot. The flags mark that we follow Rabbi Yehuda and that the pile caused damage. Even he exempts only when there was no damage; if it damaged, one pays. -/
namespace Talmud.ManurePiledForThirtyDays
open Catalog

def paragraph22 : List String := ["דתניא", "ר'", "יהודה", "אומר", "בשעת", "הוצאת", "זבלים", "אדם", "מוציא", "זבלו", "לרה\"ר", "וצוברו", "כל", "שלשים", "יום", "כדי", "שיהא", "נישוף", "ברגלי", "אדם", "וברגלי", "בהמה", "שעל", "מנת", "כן", "הנחיל", "יהושע", "את", "הארץ"]
def paragraph23 : List String := ["אפי'", "תימא", "רבי", "יהודה", "מודה", "רבי", "יהודה", "שאם", "הזיק", "משלם", "מה", "שהזיק"]

def words : List String := paragraph22 ++ paragraph23
abbrev pileLimit (start days : Nat) : Nat := start + days
abbrev exemptUnderYehuda (yehudaView damaged : Bool) : Bool := yehudaView && !damaged

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 3 = ["יהודה", "אומר", "בשעת"]) else
  false

theorem textualCase (s d : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 4 = ["וצוברו", "כל", "שלשים", "יום"]) ∧
    (s = 0 → d = 30 → pileLimit s d = 30) := by
  refine ⟨by decide, ?_⟩
  unfold pileLimit
  omega

theorem consequence (y d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 5 = ["שאם", "הזיק", "משלם", "מה", "שהזיק"]) ∧
    (exemptUnderYehuda y d = true ↔ y = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases d <;> decide

end Talmud.ManurePiledForThirtyDays
