import VerifiedTalmud.Catalog
/-! 8b:10–12. The doubled verbs forbid rival wives and forbidden relations. The first flag is that there are two he could take; the second that levirate marriage applies. He uses it for Rabbi Shimon’s teaching. Where there are two he could take, both are permitted; otherwise both are forbidden. The first flag is that there are two he could take; the second that levirate marriage applies. -/
namespace Talmud.TakeAndTakeHer
open Catalog

def paragraph10 : List String := ["גופא", "רבי", "אומר", "ולקח", "ולקחה", "ויבם", "ויבמה", "לאסור", "צרות", "ועריות", "מידי", "צרות", "כתיבא", "הכא", "ועוד", "צרות", "מלצרור", "נפקא"]
def paragraph11 : List String := ["לצרור", "מפיק", "ליה", "רבי", "לכדרבי", "שמעון"]
def paragraph12 : List String := ["צרה", "הכא", "כתיב", "ה\"ק", "א\"כ", "לימא", "קרא", "ולקח", "מאי", "ולקחה", "כל", "היכא", "דאיכא", "תרי", "לקוחין", "דאי", "בעי", "נסיב", "האי", "ואי", "בעי", "נסיב", "האי", "שריא", "ואי", "לא", "תרוייהו", "אסירין"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev permittedRival (choiceOfTwo : Bool) (levirateApplies : Bool) : Bool := choiceOfTwo || !levirateApplies

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["גופא", "רבי", "אומר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 2 = ["לכדרבי", "שמעון"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 7 = ["ולקח", "ולקחה", "ויבם", "ויבמה", "לאסור", "צרות", "ועריות"]) ∧
    (permittedRival false true = false ∧ permittedRival true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 6 = ["לצרור", "מפיק", "ליה", "רבי", "לכדרבי", "שמעון"]) ∧
    (permittedRival c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TakeAndTakeHer
