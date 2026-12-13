import VerifiedTalmud.Catalog
/-! 11b:1–2. Fix the conditional ban and assume no separate release. Compare Rav’s stated requirement with a hypothetical rule that fulfillment alone ends the ban. Compare explicit release alone with release or fulfillment. The intercession in the narrative motivates distinguishing a later intervention from fulfilling a condition. -/
namespace Talmud.JudahReleaseRequirement
open Catalog

def paragraph1 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "נידוי", "על", "תנאי", "צריך", "הפרה", "מנלן", "מיהודה", "דכתיב", "(בראשית", "מג,", "ט)", "אם", "לא", "הביאותיו", "אליך", "וגו'", "וא\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "מאי", "דכתיב", "(דברים", "לג,", "ו)", "יחי", "ראובן", "ואל", "ימות", "וגו'", "וזאת", "ליהודה"]
def paragraph2 : List String := ["כל", "אותן", "מ'", "שנה", "שהיו", "ישראל", "במדבר", "עצמותיו", "של", "יהודה", "היו", "מגולגלין", "בארון", "עד", "שעמד", "משה", "ובקש", "עליו", "רחמים", "אמר", "לפניו", "רבונו", "של", "עולם", "מי", "גרם", "לראובן", "שיודה", "יהודה", "(דברים", "לג,", "ז)", "וזאת", "ליהודה", "שמע", "ה'", "קול", "יהודה"]

def words : List String := paragraph1 ++ paragraph2
abbrev persists (conditional released : Bool) := conditional = true ∧ released = false

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «judah» then decide ((words.drop 11).take 1 = ["מיהודה"]) else
  if p = «moses» then decide ((words.drop 54).take 1 = ["משה"]) else
  if p = «reuben» then decide ((words.drop 33).take 1 = ["ראובן"]) else
  false

theorem textualCase (fulfilled : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «judah» = true ∧
     inPassage «moses» = true ∧
     inPassage «reuben» = true ∧
     (words.drop 0).take 10 = ["אמר", "רב", "יהודה", "אמר", "רב", "נידוי", "על", "תנאי", "צריך", "הפרה"] ∧
     (words.drop 10).take 2 = ["מנלן", "מיהודה"]) ∧
    ((persists true false ↔ fulfilled = false) ↔ fulfilled = false) := by
  refine ⟨by decide, ?_⟩
  cases fulfilled <;> decide

theorem consequence (released fulfilled : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «judah» = true ∧
     inPassage «moses» = true ∧
     inPassage «reuben» = true ∧
     (words.drop 5).take 5 = ["נידוי", "על", "תנאי", "צריך", "הפרה"] ∧
     (words.drop 52).take 6 = ["עד", "שעמד", "משה", "ובקש", "עליו", "רחמים"]) ∧
    ((persists true released ∧ ¬ (released = false ∧ fulfilled = false)) ↔ released = false ∧ fulfilled = true) := by
  refine ⟨by decide, ?_⟩
  cases released <;> cases fulfilled <;> decide

end Talmud.JudahReleaseRequirement
