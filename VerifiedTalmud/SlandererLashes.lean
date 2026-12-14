import VerifiedTalmud.Catalog
/-! 45b:13–14. A true flag means the marriage was consummated. Rabbi Eliezer ben Yaakov is not linked in Lean because the catalog lists two people of that name. One statement concerns biblical lashes and the other rabbinic lashes for rebelliousness, which apply in any case. -/
namespace Talmud.SlandererLashes
open Catalog

def paragraph13 : List String := ["איכא", "דאמרי", "כולה", "כרבי", "אליעזר", "בן", "יעקב", "והכי", "קאמר", "המוציא", "שם", "רע", "לוקה", "ונותן", "מאה", "סלע", "והוא", "שבעל", "רבי", "יהודה", "אומר", "ללקות", "לוקה", "מ\"מ"]
def paragraph14 : List String := ["וסבר", "רבי", "יהודה", "ללקות", "לוקה", "מ\"מ", "והתניא", "רבי", "יהודה", "אומר", "בעל", "לוקה", "לא", "בעל", "אינו", "לוקה", "אמר", "רב", "נחמן", "בר", "יצחק", "לוקה", "מכת", "מרדות", "מדרבנן"]

def words : List String := paragraph13 ++ paragraph14
abbrev biblicalLashes (consummated : Bool) := consummated
abbrev anyLashes (_consummated : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 42).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 12).take 6 = ["לוקה", "ונותן", "מאה", "סלע", "והוא", "שבעל"]) ∧
    (biblicalLashes c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 34).take 6 = ["בעל", "לוקה", "לא", "בעל", "אינו", "לוקה"] ∧
     (words.drop 45).take 4 = ["לוקה", "מכת", "מרדות", "מדרבנן"]) ∧
    (biblicalLashes c ≠ anyLashes c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SlandererLashes
