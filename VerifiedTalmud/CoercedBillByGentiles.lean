import VerifiedTalmud.Catalog
/-! 88b:6–8. He says it is valid by Torah law when the compulsion was lawful, and that the Sages invalidated it. On his reasoning an unlawful compulsion by gentiles should at least disqualify the woman as with a Jewish court, yet it is treated as nothing. The model keeps only the Torah-law distinction he drew. -/
namespace Talmud.CoercedBillByGentiles
open Catalog

def paragraph6 : List String := ["אמר", "רב", "משרשיא", "דבר", "תורה", "גט", "מעושה", "בעובדי", "כוכבי'", "כשר", "ומה", "טעם", "אמרו", "פסול", "שלא", "תהא", "כל", "אחת", "ואחת", "הולכת", "ותולה", "עצמה", "בעובד", "כוכבי'", "ומפקעת", "עצמה", "מיד", "בעלה"]
def paragraph7 : List String := ["אי", "הכי", "שלא", "כדין", "אפי'", "ריח", "הגט", "אין", "בו", "ונהוי", "שלא", "כדין", "כישראל", "ומפסיל", "נמי", "לפסול"]
def paragraph8 : List String := ["אלא", "הא", "דרב", "משרשיא", "בדותא", "היא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev validByTorah (accordingToLaw : Bool) := accordingToLaw

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 2).take 1 = ["משרשיא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 3).take 5 = ["דבר", "תורה", "גט", "מעושה", "בעובדי"]) ∧
    (validByTorah true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 44).take 6 = ["אלא", "הא", "דרב", "משרשיא", "בדותא", "היא"]) ∧
    (validByTorah l = false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.CoercedBillByGentiles
