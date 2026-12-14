import VerifiedTalmud.Catalog
/-! 117a:10. The first flag marks coercion by gentiles, the second showing another’s money. Rav Huna bar Yehuda reports that he held him liable, coercion notwithstanding; Rava’s reaction follows in the next paragraph. The flag marks his visit from Bei Evyonei; Rava asked him on that occasion. -/
namespace Talmud.ShowingAnothersMoneyUnderDuress
open Catalog

def words : List String := ["רב", "הונא", "בר", "יהודה", "איקלע", "לבי", "אביוני", "אתא", "לקמיה", "דרבא", "א\"ל", "כלום", "מעשה", "בא", "לידך", "א\"ל", "ישראל", "שאנסוהו", "עובדי", "כוכבים", "והראה", "ממון", "חבירו", "בא", "לידי", "וחייבתיו"]

abbrev ruledLiable (_coerced showedAnothersMoney : Bool) := showedAnothersMoney
def askedBy (visitAbiyonei : Bool) : Option Person := if visitAbiyonei then some «rava» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 0).take 4 = ["רב", "הונא", "בר", "יהודה"]) else
  if p = «rava» then decide ((words.drop 9).take 1 = ["דרבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 6 = ["והראה", "ממון", "חבירו", "בא", "לידי", "וחייבתיו"]) ∧
    (ruledLiable true true = true ∧ ruledLiable c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 8 = ["אתא", "לקמיה", "דרבא", "א\"ל", "כלום", "מעשה", "בא", "לידך"]) ∧
    (askedBy true = some «rava» ∧ askedBy false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShowingAnothersMoneyUnderDuress
