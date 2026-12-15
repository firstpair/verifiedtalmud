import VerifiedTalmud.Catalog
/-! 23a:27–28. The litigant accepted one witness as if he were two; otherwise one witness counts as one. First flag: the view of Rabbi Meir; second: the litigant accepted the judge. Rabbi Meir lets him retract; the Rabbis do not. ר"מ is read as Rabbi Meir, as the mishna (24a) has it. -/
namespace Talmud.TrustedHerdsmenAndRetraction
open Catalog

def paragraph27 : List String := ["לעולם", "לממון", "לא", "צריכא", "דקבליה", "עליה", "כבי", "תרי"]
def paragraph28 : List String := ["מאי", "קמ\"ל", "דמצי", "הדר", "ביה", "תנינא", "אמר", "לו", "נאמן", "עלי", "אבא", "נאמן", "עלי", "אביך", "נאמנין", "עלי", "ג'", "רועי", "בקר", "ר\"מ", "אומר", "יכול", "לחזור", "בו", "וחכ\"א", "אינו", "יכול", "לחזור", "בו"]

def words : List String := paragraph27 ++ paragraph28
abbrev witnessWeight (acceptedAsTwo : Bool) : Nat := if acceptedAsTwo then 2 else 1
abbrev mayRetract (meirView acceptedJudge : Bool) : Bool := !acceptedJudge || meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 27).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 4 = ["דקבליה", "עליה", "כבי", "תרי"]) ∧
    (witnessWeight true = 2 ∧ witnessWeight false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 28).take 9 = ["אומר", "יכול", "לחזור", "בו", "וחכ\"א", "אינו", "יכול", "לחזור", "בו"]) ∧
    (mayRetract true a = true ∧ mayRetract false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TrustedHerdsmenAndRetraction
