import VerifiedTalmud.Catalog
/-! 65b:10–11. Assume the residents made an eruv, as he stipulates. The flag records a gentile resident. Count one resident for each person named in the two courtyards. -/
namespace Talmud.GentileInOuterCourtyard
open Catalog

def paragraph10 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "לעולם", "כר'", "אליעזר", "בן", "יעקב", "וכרבי", "עקיבא", "והכא", "במאי", "עסקינן", "כגון", "שעירבו", "וטעמא", "דאיכא", "נכרי", "דאסיר", "אבל", "ליכא", "נכרי", "לא", "אסיר"]
def paragraph11 : List String := ["בעא", "מיניה", "רבי", "אליעזר", "מרב", "ישראל", "ונכרי", "בחיצונה", "וישראל", "בפנימית", "מהו", "התם", "טעמא", "משום", "דשכיח", "דדייר", "דמירתת", "נכרי", "וסבר", "השתא", "אתי", "ישראל", "ואמר", "לי", "ישראל", "דהוה", "גבך", "היכא"]

def words : List String := paragraph10 ++ paragraph11
abbrev restricts (gentile : Bool) := gentile

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 2).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rabbi-akiva» then decide ((words.drop 12).take 1 = ["עקיבא"]) else
  if p = «rav» then decide ((words.drop 31).take 1 = ["מרב"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 8 = ["דאיכא", "נכרי", "דאסיר", "אבל", "ליכא", "נכרי", "לא", "אסיר"]) ∧
    (restricts g = false ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (o i : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav» = true ∧
     (words.drop 32).take 6 = ["ישראל", "ונכרי", "בחיצונה", "וישראל", "בפנימית", "מהו"]) ∧
    (o = 2 → i = 1 → o + i = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GentileInOuterCourtyard
