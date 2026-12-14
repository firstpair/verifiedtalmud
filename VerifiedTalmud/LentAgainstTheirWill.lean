import VerifiedTalmud.Catalog
/-! 9b:3–5. One version says against the will of the Egyptians and another against the will of Israel. The next paragraph gives a reason for each. The stock figure is arbitrary. The second image in the paragraph is attributed by abbreviation and is not modeled. -/
namespace Talmud.LentAgainstTheirWill
open Catalog

def paragraph3 : List String := ["(שמות", "יב,", "לו)", "וישאלום", "א\"ר", "אמי", "מלמד", "שהשאילום", "בעל", "כרחם", "איכא", "דאמרי", "בעל", "כרחם", "דמצרים", "וא\"ד", "בעל", "כרחם", "דישראל"]
def paragraph4 : List String := ["מ\"ד", "בעל", "כרחם", "דמצרים", "דכתיב", "(תהלים", "סח,", "יג)", "ונות", "בית", "תחלק", "שלל", "מ\"ד", "בעל", "כרחם", "דישראל", "משום", "משוי:"]
def paragraph5 : List String := ["(שמות", "יב,", "לו)", "וינצלו", "את", "מצרים", "א\"ר", "אמי", "מלמד", "שעשאוה", "כמצודה", "שאין", "בה", "דגן", "ור\"ל", "אמר", "עשאוה", "כמצולה", "שאין", "בה", "דגים:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev readings : List String := ["דמצרים", "דישראל"]
abbrev grainLeft (emptied : Bool) (stock : Nat) : Nat := if emptied then 0 else stock

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 5).take 1 = ["אמי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 12).take 3 = ["בעל", "כרחם", "דמצרים"] ∧
     (words.drop 16).take 3 = ["בעל", "כרחם", "דישראל"]) ∧
    (readings.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 46).take 5 = ["שעשאוה", "כמצודה", "שאין", "בה", "דגן"]) ∧
    (grainLeft true 100 = 0 ∧ grainLeft false 100 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LentAgainstTheirWill
