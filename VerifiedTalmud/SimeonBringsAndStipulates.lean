import VerifiedTalmud.Catalog
/-! 105a:21–22. Rabbi Shimon holds that one in doubt brings an offering and stipulates; the model applies it when the case is uncertain. In the baraita on the metzora in doubt: on the next day he brings his guilt offering with its log of oil, with a stipulation. -/
namespace Talmud.SimeonBringsAndStipulates
open Catalog

def paragraph21 : List String := ["אביי", "אמר", "אפילו", "תימא", "רבי", "שמעון", "שמעינן", "ליה", "לרבי", "שמעון", "דאמר", "מייתי", "ומתני"]
def paragraph22 : List String := ["דתניא", "רבי", "שמעון", "אומר", "למחרת", "מביא", "אשמו", "ולוגו"]

def words : List String := paragraph21 ++ paragraph22
abbrev bringsWithCondition (simeonView uncertain : Bool) := simeonView && uncertain
abbrev bringsGuiltAndLog (nextDay metzora : Bool) := nextDay && metzora

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אביי", "אמר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 8).take 2 = ["לרבי", "שמעון"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 7 = ["שמעינן", "ליה", "לרבי", "שמעון", "דאמר", "מייתי", "ומתני"]) ∧
    (bringsWithCondition true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 7 = ["רבי", "שמעון", "אומר", "למחרת", "מביא", "אשמו", "ולוגו"]) ∧
    (bringsGuiltAndLog true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SimeonBringsAndStipulates
