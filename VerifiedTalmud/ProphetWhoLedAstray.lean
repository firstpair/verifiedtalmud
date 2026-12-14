import VerifiedTalmud.Catalog
/-! 84a:16–17. The codes are 1 for stoning, the view of the Rabbis, and 4 for strangulation, the view of Rabbi Shimon. One is the Mishnah and one the baraita. -/
namespace Talmud.ProphetWhoLedAstray
open Catalog

def paragraph16 : List String := ["במאי", "קמיפלגי", "רבי", "עקיבא", "ורבי", "יוחנן", "בן", "נורי", "בפלוגתא", "דרבי", "שמעון", "ורבנן", "דתניא", "נביא", "שהדיח", "בסקילה", "ר\"ש", "אומר", "בחנק", "הא", "אנן", "תנן", "רבי", "עקיבא", "אומר", "בחנק"]
def paragraph17 : List String := ["תרי", "תנאי", "ואליבא", "דרבי", "עקיבא", "מתניתין", "ר'", "שמעון", "ואליבא", "דר'", "עקיבא", "ברייתא", "רבנן", "ואליבא", "דרבי", "עקיבא:"]

def words : List String := paragraph16 ++ paragraph17
abbrev penalty (followsShimon : Bool) : Nat := if followsShimon then 4 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 6 = ["רבי", "עקיבא", "ורבי", "יוחנן", "בן", "נורי"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 4).take 4 = ["ורבי", "יוחנן", "בן", "נורי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 3 = ["דרבי", "שמעון", "ורבנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 3 = ["נביא", "שהדיח", "בסקילה"]) ∧
    (penalty false = 1 ∧ penalty true = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m b : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 26).take 5 = ["תרי", "תנאי", "ואליבא", "דרבי", "עקיבא"]) ∧
    (m = 1 → b = 1 → m + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ProphetWhoLedAstray
