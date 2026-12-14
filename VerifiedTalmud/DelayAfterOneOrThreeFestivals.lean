import VerifiedTalmud.Catalog
/-! 4b:4–5. The first flag marks that three Festivals have passed and the second that Sukkot was the last of them. Rabbi Meir’s single Festival is taken from the dispute stated before this span; the paragraph gives only his verse. -/
namespace Talmud.DelayAfterOneOrThreeFestivals
open Catalog

def paragraph4 : List String := ["ורבי", "שמעון", "אומר", "אינו", "צריך", "לומר", "בחג", "הסוכות", "שבו", "דיבר", "הכתוב", "למה", "נאמר", "לומר", "שזה", "אחרון"]
def paragraph5 : List String := ["ורבי", "מאיר", "מ\"ט", "דכתיב", "(דברים", "יב,", "ה)", "ובאת", "שמה", "והבאתם", "שמה"]

def words : List String := paragraph4 ++ paragraph5
abbrev transgresses (threePassed sukkotLast : Bool) := threePassed && sukkotLast

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["ורבי", "שמעון", "אומר"]) else
  if p = «rabbi-meir» then decide ((words.drop 16).take 2 = ["ורבי", "מאיר"]) else
  false

theorem textualCase (p l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 13).take 3 = ["לומר", "שזה", "אחרון"]) ∧
    (transgresses p l = true ↔ (p = true ∧ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

theorem consequence (meir shimon : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 4 = ["ובאת", "שמה", "והבאתם", "שמה"]) ∧
    (meir = 1 → shimon = 3 → meir < shimon ∧ shimon - meir = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DelayAfterOneOrThreeFestivals
