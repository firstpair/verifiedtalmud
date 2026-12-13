import VerifiedTalmud.Catalog
/-! 6b:24. Compare positive quantities only and the classes at issue. The any-amount test differs from Rabbi Yehuda’s rule exactly for the exempt offices or for an amount smaller than an olive. Above a positive threshold, the amount no longer distinguishes outcomes for an ordinary recipient. For an exempt office no amount suffices. -/
namespace Talmud.MeirAndTheTwoAnointingDisputes
open Catalog

def words : List String := ["תניא", "אידך", "הסך", "בשמן", "המשחה", "לבהמה", "וכלים", "לעובדי", "כוכבים", "ומתים", "פטור", "למלכים", "ולכהנים", "ר\"מ", "מחייב", "ור'", "יהודה", "פוטר", "וכמה", "יסוך", "ויהא", "חייב", "ר'", "מאיר", "אומר", "כל", "שהוא", "רבי", "יהודה", "אומר", "כזית", "והאמר", "ר\"י", "פטור", "כי", "פטר", "ר'", "יהודה", "גבי", "מלכים", "וכהנים", "גבי", "הדיוט", "מחייב"]

def judah (privileged : Bool) (amount olive : Nat) := privileged = false ∧ olive ≤ amount

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 23).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (p : Bool) (a u : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 4 = ["למלכים", "ולכהנים", "ר\"מ", "מחייב"] ∧
     (words.drop 23).take 4 = ["מאיר", "אומר", "כל", "שהוא"] ∧
     (words.drop 27).take 4 = ["רבי", "יהודה", "אומר", "כזית"]) ∧
    (0 < a → (¬ judah p a u ↔ p = true ∨ a < u)) := by
  refine ⟨by decide, ?_⟩
  intro h; cases p <;> simp [judah]

theorem consequence (u a : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 7 = ["כי", "פטר", "ר'", "יהודה", "גבי", "מלכים", "וכהנים"] ∧
     (words.drop 41).take 3 = ["גבי", "הדיוט", "מחייב"]) ∧
    (0 < u → (judah false a u ∧ ¬ judah true a u ↔ u ≤ a)) := by
  refine ⟨by decide, ?_⟩
  simp [judah]

end Talmud.MeirAndTheTwoAnointingDisputes
