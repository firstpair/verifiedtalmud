import VerifiedTalmud.Catalog
/-! 32a:6–7. Track only disqualification established by this report. Failure to establish it leaves Rav Pappa’s dilemma open. Preserve the parenthesized attribution to Rabbi Yohanan in the transmission from Rabbi Yehoshua ben Levi. -/
namespace Talmud.TwoReportsOfTheSplitTwinLeaf
open Catalog

def paragraph6 : List String := ["בעי", "רב", "פפא", "נחלקה", "התיומת", "מהו", "תא", "שמע", "דאמר", "(ר'", "יוחנן)", "אמר", "ר'", "יהושע", "בן", "לוי", "ניטלה", "התיומת", "פסול", "מאי", "לאו", "הוא", "הדין", "נחלקה", "לא", "ניטלה", "שאני", "דהא", "חסר", "ליה"]
def paragraph7 : List String := ["איכא", "דאמרי", "אמר", "(ר'", "יוחנן)", "אמר", "ריב\"ל", "נחלקה", "התיומת", "נעשה", "כמי", "שניטלה", "התיומת", "ופסול:"]

def words : List String := paragraph6 ++ paragraph7
abbrev establishedDefect (later removed split : Bool) := removed || (later && split)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["(ר'", "יוחנן)"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 12).take 4 = ["ר'", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 6 = ["בעי", "רב", "פפא", "נחלקה", "התיומת", "מהו"] ∧
     (words.drop 16).take 3 = ["ניטלה", "התיומת", "פסול"] ∧
     (words.drop 24).take 6 = ["לא", "ניטלה", "שאני", "דהא", "חסר", "ליה"]) ∧
    (establishedDefect false r s = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (r s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 30).take 2 = ["איכא", "דאמרי"] ∧
     (words.drop 37).take 7 = ["נחלקה", "התיומת", "נעשה", "כמי", "שניטלה", "התיומת", "ופסול:"]) ∧
    (establishedDefect false r s ≠ establishedDefect true r s ↔ r = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.TwoReportsOfTheSplitTwinLeaf
