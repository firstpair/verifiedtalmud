import VerifiedTalmud.Catalog
/-! 12b:9–10. A true flag marks a woman occupied with ritually pure foods, the case to which the passage assigns Shmuel’s second statement. Compare two women under the same test. They differ exactly when only one is occupied with pure foods. -/
namespace Talmud.ExaminationAndPureFoods
open Catalog

def paragraph9 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כר'", "חנינא", "בן", "אנטיגנוס", "ובמאי", "אי", "בעסוקה", "בטהרות", "הא", "אמרה", "שמואל", "חדא", "זימנא"]
def paragraph10 : List String := ["ואי", "בשאינה", "עסוקה", "בטהרות", "הא", "אמר", "כל", "לבעלה", "לא", "בעיא", "בדיקה", "דא\"ר", "זירא", "א\"ר", "אבא", "בר", "ירמיה", "אמר", "שמואל", "אשה", "שאין", "לה", "וסת", "אסורה", "לשמש", "עד", "שתבדוק", "ואוקימנא", "לה", "בעסוקה", "בטהרות", "מאן", "דמתני", "הא", "לא", "מתני", "הא"]

def words : List String := paragraph9 ++ paragraph10
abbrev needsCheck (pureFoods : Bool) := pureFoods

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 7).take 3 = ["חנינא", "בן", "אנטיגנוס"]) else
  if p = «rav-zera» then decide ((words.drop 31).take 1 = ["זירא"]) else
  if p = «rebbi-abba-b-jeremiah» then decide ((words.drop 33).take 3 = ["אבא", "בר", "ירמיה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rebbi-abba-b-jeremiah» = true ∧
     (words.drop 11).take 8 = ["אי", "בעסוקה", "בטהרות", "הא", "אמרה", "שמואל", "חדא", "זימנא"]) ∧
    (needsCheck p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rebbi-abba-b-jeremiah» = true ∧
     (words.drop 38).take 8 = ["אשה", "שאין", "לה", "וסת", "אסורה", "לשמש", "עד", "שתבדוק"]) ∧
    (needsCheck a ≠ needsCheck b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ExaminationAndPureFoods
