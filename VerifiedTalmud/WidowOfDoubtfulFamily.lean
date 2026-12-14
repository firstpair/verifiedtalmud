import VerifiedTalmud.Catalog
/-! 14a:4–5. A true flag marks marriage and a false flag an illicit union. Rava distinguishes marriage from an illicit union. -/
namespace Talmud.WidowOfDoubtfulFamily
open Catalog

def paragraph4 : List String := ["רמי", "ליה", "אביי", "לרבא", "ומי", "אמר", "רבי", "יהושע", "אינה", "נאמנת", "ורמינהו", "העיד", "ר'", "יהושע", "ורבי", "יהודה", "בן", "בתירא", "על", "אלמנת", "עיסה", "שהיא", "כשרה", "לכהונה"]
def paragraph5 : List String := ["א\"ל", "הכי", "השתא", "התם", "אשה", "נישאת", "בודקת", "ונישאת", "הכא", "אשה", "מזנה", "בודקת", "ומזנה"]

def words : List String := paragraph4 ++ paragraph5
abbrev presumedChecked (marriage : Bool) := marriage

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 6).take 2 = ["רבי", "יהושע"]) else
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((words.drop 15).take 3 = ["יהודה", "בן", "בתירא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 18).take 6 = ["על", "אלמנת", "עיסה", "שהיא", "כשרה", "לכהונה"]) ∧
    (presumedChecked m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 28).take 4 = ["אשה", "נישאת", "בודקת", "ונישאת"] ∧
     (words.drop 33).take 4 = ["אשה", "מזנה", "בודקת", "ומזנה"]) ∧
    (presumedChecked m ≠ presumedChecked (!m)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WidowOfDoubtfulFamily
