import VerifiedTalmud.Catalog
/-! 29b:1–2. The first flag holds that what causes money counts as money, the second that the leaven has value after Passover. Whether what causes money counts as money; all agree that consecrated items are not redeemed to feed dogs. -/
namespace Talmud.ConsecratedLeavenAndMisuse
open Catalog

def paragraph1 : List String := ["להא", "שמעתא", "משמיה", "דרב", "יוסף", "בהא", "לישנא", "דכולי", "עלמא", "אין", "פודין", "את", "הקדשים", "להאכילן", "לכלבים", "והכא", "בהא", "קמיפלגי", "בדבר", "הגורם", "לממון", "כממון", "דמי"]
def paragraph2 : List String := ["מאן", "דאמר", "מעל", "קסבר", "דבר", "הגורם", "לממון", "כממון", "דמי", "ומאן", "דאמר", "לא", "מעל", "קסבר", "דבר", "הגורם", "לממון", "לאו", "כממון", "דמי"]

def words : List String := paragraph1 ++ paragraph2
abbrev misused (causesMoneyIsMoney benefitAfterPesach : Bool) := causesMoneyIsMoney && benefitAfterPesach

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 3 = ["משמיה", "דרב", "יוסף"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 32).take 4 = ["ומאן", "דאמר", "לא", "מעל"]) ∧
    (misused false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 16).take 4 = ["בהא", "קמיפלגי", "בדבר", "הגורם"]) ∧
    (misused true true = true ∧ misused true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsecratedLeavenAndMisuse
