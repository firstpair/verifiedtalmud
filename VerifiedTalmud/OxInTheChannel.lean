import VerifiedTalmud.Catalog
/-! 50b:17–18. Take the full day as twenty-four hours. Rav Naḥman holds that a damaging impact exists under ten handbreadths. -/
namespace Talmud.OxInTheChannel
open Catalog

def paragraph17 : List String := ["ההוא", "תורא", "דנפל", "לאריתא", "דדלאי", "שחטיה", "מריה", "טרפיה", "רב", "נחמן"]
def paragraph18 : List String := ["אמר", "רב", "נחמן", "אי", "שקיל", "מריה", "דהאי", "תורא", "קבא", "דקמחא", "ואזל", "תנא", "בי", "מדרשא", "אם", "שהתה", "מעת", "לעת", "כשירה", "לא", "אפסדיה", "לתורא", "דשוה", "כמה", "קבי", "אלמא", "קסבר", "ר\"נ", "יש", "חבטה", "בפחות", "מעשרה"]

def words : List String := paragraph17 ++ paragraph18


def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 9).take 1 = ["נחמן"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 24).take 5 = ["אם", "שהתה", "מעת", "לעת", "כשירה"]) ∧
    (24 ≤ h → ¬ h < 24) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 38).take 4 = ["יש", "חבטה", "בפחות", "מעשרה"]) ∧
    (d = 9 → d < 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OxInTheChannel
