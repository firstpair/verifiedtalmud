import VerifiedTalmud.Catalog
/-! 20a:2. Numbering from Nisan gives Nisan and Tishrei distinct positions in a list of length two. The proposed explanation appeals to sanctification by observation even with a predictable short month. The travel months are those being proclaimed. -/
namespace Talmud.WitnessTravelInTheTwoNamedMonths
open Catalog

def words : List String := ["איכא", "דאמרי", "א\"ר", "נחמן", "אף", "אנן", "נמי", "תנינא", "על", "שני", "חדשים", "מחללין", "את", "השבת", "על", "ניסן", "ועל", "תשרי", "אי", "אמרת", "בשלמא", "לעולם", "חסר", "משום", "הכי", "מחללינן", "דמצוה", "לקדש", "על", "הראייה"]

abbrev months114 := [1,7] -- Nisan first
abbrev travel114 (m : Nat) := m ∈ months114

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 1 = ["נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 10 = ["על", "שני", "חדשים", "מחללין", "את", "השבת", "על", "ניסן", "ועל", "תשרי"]) ∧
    (months114.length = 2 ∧ months114.Nodup ∧ travel114 1 ∧ travel114 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 18).take 12 = ["אי", "אמרת", "בשלמא", "לעולם", "חסר", "משום", "הכי", "מחללינן", "דמצוה", "לקדש", "על", "הראייה"]) ∧
    (¬ travel114 6 ∧ travel114 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessTravelInTheTwoNamedMonths
