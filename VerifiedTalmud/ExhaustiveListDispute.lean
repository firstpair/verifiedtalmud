import VerifiedTalmud.Catalog
/-! 54a:15–16. A true last flag takes the list of treifot as exact, a false one the list of permitted cases. Rav Mattana’s case of a dislocated thigh is the test. The model compares the readings for a defect that appears on neither list and does not include Rabbi Yoḥanan’s appeal to the general rule. -/
namespace Talmud.ExhaustiveListDispute
open Catalog

def paragraph15 : List String := ["גמ'", "אתמר", "רבי", "יוחנן", "אמר", "אלו", "טרפות", "דוקא", "ור'", "שמעון", "בן", "לקיש", "אמר", "אלו", "כשרות", "דוקא"]
def paragraph16 : List String := ["במאי", "קא", "מיפלגי", "בדרב", "מתנא", "דאמר", "רב", "מתנא", "האי", "בוקא", "דאטמא", "דשף", "מדוכתיה", "טרפה", "ר'", "יוחנן", "אמר", "אלו", "טרפות", "דוקא", "תנא", "טרפות", "ותנא", "זה", "הכלל"]

def words : List String := paragraph15 ++ paragraph16
abbrev treifa (listedTreifa listedKosher treifotExact : Bool) := if treifotExact then listedTreifa else !listedKosher

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rav-matenah» then decide ((words.drop 20).take 1 = ["מתנא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 5).take 3 = ["אלו", "טרפות", "דוקא"] ∧
     (words.drop 13).take 3 = ["אלו", "כשרות", "דוקא"]) ∧
    (treifa false false e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 24).take 6 = ["האי", "בוקא", "דאטמא", "דשף", "מדוכתיה", "טרפה"]) ∧
    (treifa false false a ≠ treifa false false b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ExhaustiveListDispute
