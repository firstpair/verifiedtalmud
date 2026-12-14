import VerifiedTalmud.Catalog
/-! 10b:11–12. Count the reed, sickle, axe and saw. The constant functions record a prohibition and a permission for either use. -/
namespace Talmud.FirstbornDonkeyKilling
open Catalog

def paragraph11 : List String := ["והא", "מדסיפא", "מחיים", "הוי", "רישא", "לאו", "מחיים"]
def paragraph12 : List String := ["דקתני", "סיפא", "לא", "ימיתנו", "לא", "בקנה", "ולא", "במגל", "ולא", "בקרדום", "ולא", "במגירה", "ולא", "יכניסנו", "לחדר", "וינעול", "דלת", "לפניו", "בשביל", "שימות", "ואסור", "בגיזה", "ועבודה", "דברי", "רבי", "יהודה", "ורבי", "שמעון", "מתיר"]

def words : List String := paragraph11 ++ paragraph12
abbrev yehuda (_use : Bool) := false
abbrev shimon (_use : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 32).take 1 = ["יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 34).take 1 = ["שמעון"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 8 = ["לא", "בקנה", "ולא", "במגל", "ולא", "בקרדום", "ולא", "במגירה"]) ∧
    (a = 2 → b = 2 → a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 27).take 9 = ["ואסור", "בגיזה", "ועבודה", "דברי", "רבי", "יהודה", "ורבי", "שמעון", "מתיר"]) ∧
    (∀ u : Bool, yehuda u ≠ shimon u) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornDonkeyKilling
