import VerifiedTalmud.Catalog
/-! 29b:14–15. For Abba Shaul he is first-degree for sacred food: renders two degrees impure and disqualifies one, three in all. Plain אבא שאול is abba-shaul. For Rabbi Meir he is second-degree: renders one impure and disqualifies one, two in all. -/
namespace Talmud.ImmersedThatDayForSacredFood
open Catalog

def paragraph14 : List String := ["דתניא", "אבא", "שאול", "אומר", "טבול", "יום", "תחילה", "לקודש", "לטמא", "שנים", "ולפסול", "אחד"]
def paragraph15 : List String := ["ר'", "מאיר", "אומר", "מטמא", "אחד", "ופוסל", "אחד", "וחכמים", "אומרים", "כשם", "שפוסל", "אוכלי", "תרומה", "ומשקי", "תרומה", "כך", "פוסל", "אוכלי", "קודש", "ומשקי", "קודש"]

def words : List String := paragraph14 ++ paragraph15
abbrev renders (abbaShaul : Bool) : Nat := if abbaShaul then 2 else 1
abbrev degreesReached (impure disqualified : Nat) : Nat := impure + disqualified

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 1).take 2 = ["אבא", "שאול"]) else
  if p = «rabbi-meir» then decide ((words.drop 12).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 8 = ["טבול", "יום", "תחילה", "לקודש", "לטמא", "שנים", "ולפסול", "אחד"]) ∧
    (renders true = 2 ∧ degreesReached (renders true) 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 4 = ["מטמא", "אחד", "ופוסל", "אחד"]) ∧
    (renders false = 1 ∧ degreesReached (renders false) 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImmersedThatDayForSacredFood
