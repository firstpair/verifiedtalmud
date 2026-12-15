import VerifiedTalmud.Catalog
/-! 118a:22. In this version reported by Rava, the first coordinate records acquisition merely by watching. Use the stated four zuz for the deterrent payment. Zero records absence of this enactment under Rabbi Yosei. -/
namespace Talmud.TheFourZuzPaymentForWatching
open Catalog

def words : List String := ["איכא", "דאמרי", "רבא", "אמר", "דכ\"ע", "הבטה", "בהפקר", "לא", "קני", "והכא", "בחיישינן", "לבעלי", "זרועות", "קמיפלגי", "דת\"ק", "סבר", "דתקינו", "רבנן", "למיתב", "ליה", "ארבע", "זוזי", "כי", "היכי", "דלישמעי", "בעלי", "זרועות", "וליפרשו", "מינייהו", "ור'", "יוסי", "סבר", "לא", "תקינו"]

abbrev policy (yose : Bool) : Bool × Nat := (false, if yose then 0 else 4)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 29).take 2 = ["ור'", "יוסי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 7 = ["רבא", "אמר", "דכ\"ע", "הבטה", "בהפקר", "לא", "קני"]) ∧
    ((policy y).1 = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 16).take 6 = ["דתקינו", "רבנן", "למיתב", "ליה", "ארבע", "זוזי"] ∧
     (words.drop 29).take 5 = ["ור'", "יוסי", "סבר", "לא", "תקינו"]) ∧
    ((policy false).1 = (policy true).1 ∧ (policy false).2 = (policy true).2 + 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFourZuzPaymentForWatching
