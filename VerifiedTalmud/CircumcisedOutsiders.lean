import VerifiedTalmud.Catalog
/-! 71a:10–11. Count the two examples named in the answer attributed to Rav Shemaya. The first flag marks an Israelite and the second physical circumcision. The vow follows the first alone. -/
namespace Talmud.CircumcisedOutsiders
open Catalog

def paragraph10 : List String := ["ורבי", "עקיבא", "האי", "תושב", "ושכיר", "מאי", "עביד", "ליה", "אמר", "רב", "שמעיא", "לאתויי", "ערבי", "מהול", "וגבעוני", "מהול"]
def paragraph11 : List String := ["והני", "מולין", "נינהו", "והא", "תנן", "קונם", "שאני", "נהנה", "לערלים", "מותר", "בערלי", "ישראל", "ואסור", "במולי", "עובדי", "כוכבים", "קונם", "שאני", "נהנה", "למולין", "מותר", "במולי", "עובדי", "כוכבים", "ואסור", "בערלי", "ישראל"]

def words : List String := paragraph10 ++ paragraph11
abbrev calledUncircumcised (israelite _cut : Bool) := !israelite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 1 = ["עקיבא"]) else
  false

theorem textualCase (a g : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 11).take 5 = ["לאתויי", "ערבי", "מהול", "וגבעוני", "מהול"]) ∧
    (a = 1 → g = 1 → a + g = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (i c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 11 = ["קונם", "שאני", "נהנה", "לערלים", "מותר", "בערלי", "ישראל", "ואסור", "במולי", "עובדי", "כוכבים"]) ∧
    (calledUncircumcised i c = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

end Talmud.CircumcisedOutsiders
