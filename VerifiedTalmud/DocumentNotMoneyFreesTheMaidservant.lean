import VerifiedTalmud.Catalog
/-! 39b:11–12. The first flag marks a bill of manumission, the second money. Rabbi Shimon, in Rabbi Akiva’s name, reads the verse as excluding money. A bill completes it whatever money was paid. -/
namespace Talmud.DocumentNotMoneyFreesTheMaidservant
open Catalog

def paragraph11 : List String := ["דתניא", "ר'", "שמעון", "אומר", "משום", "רבי", "עקיבא", "יכול", "יהא", "כסף", "גומר", "בה", "כדרך", "ששטר", "גומר", "בה", "ת\"ל", "(ויקרא", "יט,", "כ)", "והפדה", "לא", "נפדתה"]
def paragraph12 : List String := ["אורעה", "כל", "הפרשה", "כולה", "ללא", "חופשה", "לומר", "לך", "שטר", "גומר", "בה", "ואין", "הכסף", "גומר", "בה"]

def words : List String := paragraph11 ++ paragraph12
abbrev completes (byDocument byMoney : Bool) : Bool := byDocument

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 3 = ["שמעון", "אומר", "משום"]) else
  if p = «rabbi-akiva» then decide ((words.drop 5).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 20).take 3 = ["והפדה", "לא", "נפדתה"]) ∧
    (completes false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 7 = ["שטר", "גומר", "בה", "ואין", "הכסף", "גומר", "בה"]) ∧
    (completes d m = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

end Talmud.DocumentNotMoneyFreesTheMaidservant
