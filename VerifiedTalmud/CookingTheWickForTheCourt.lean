import VerifiedTalmud.Catalog
/-! 6b:15–16. Cooking a wick is no different from cooking dyes: either is a prohibited labor. Not because a positive command overrides a prohibition, but by an a fortiori inference that applies to court executions; the flags mark the inference and a court execution. -/
namespace Talmud.CookingTheWickForTheCourt
open Catalog

def paragraph15 : List String := ["וא\"ר", "ששת", "מה", "לי", "בישול", "פתילה", "מה", "לי", "בישול", "סמנין"]
def paragraph16 : List String := ["אמר", "רב", "שימי", "בר", "אשי", "האי", "תנא", "לא", "משום", "דאתי", "עשה", "ודחי", "ל\"ת", "אלא", "משום", "דמייתי", "מק\"ו", "וה\"ק", "מה", "אני", "מקיים", "מחלליה", "מות", "יומת", "בשאר", "מלאכות", "חוץ", "ממיתת", "ב\"ד", "אבל", "מיתת", "ב\"ד", "דחיא", "שבת", "מק\"ו"]

def words : List String := paragraph15 ++ paragraph16
abbrev isLabor (cookingWick cookingDyes : Bool) : Bool := cookingWick || cookingDyes
abbrev courtOverrides (aFortiori courtDeath : Bool) : Bool := aFortiori && courtDeath

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 3 = ["ששת", "מה", "לי"]) else
  if p = «rav-shimi-b-ashi» then decide ((words.drop 12).take 3 = ["שימי", "בר", "אשי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 2).take 8 = ["מה", "לי", "בישול", "פתילה", "מה", "לי", "בישול", "סמנין"]) ∧
    (isLabor true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 23).take 4 = ["אלא", "משום", "דמייתי", "מק\"ו"]) ∧
    (courtOverrides true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CookingTheWickForTheCourt
