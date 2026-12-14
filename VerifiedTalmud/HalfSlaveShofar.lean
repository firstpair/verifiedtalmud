import VerifiedTalmud.Catalog
/-! 29a:14–16. The first flag marks blowing for himself. His objection is that the slave side cannot serve the free side. A teaching supports him. -/
namespace Talmud.HalfSlaveShofar
open Catalog

def paragraph14 : List String := ["מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "אינו", "מוציא", "לא", "את", "מינו", "ולא", "את", "שאינו", "מינו:", "אמר", "רב", "הונא", "ולעצמו", "מוציא"]
def paragraph15 : List String := ["א\"ל", "רב", "נחמן", "לרב", "הונא", "מאי", "שנא", "לאחרים", "דלא", "דלא", "אתי", "צד", "עבדות", "ומפיק", "צד", "חירות", "לעצמו", "נמי", "לא", "אתי", "צד", "עבדות", "דידיה", "ומפיק", "צד", "חירות", "דידיה"]
def paragraph16 : List String := ["אלא", "אר\"נ", "אף", "לעצמו", "אינו", "מוציא", "תניא", "נמי", "הכי", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "אף", "לעצמו", "אינו", "מוציא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev discharges (forHimself hunaView : Bool) := forHimself && hunaView

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 15).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 21).take 3 = ["רב", "נחמן", "לרב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 18).take 2 = ["ולעצמו", "מוציא"]) ∧
    (discharges s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 49).take 4 = ["אף", "לעצמו", "אינו", "מוציא"]) ∧
    (discharges s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HalfSlaveShofar
