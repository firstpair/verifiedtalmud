import VerifiedTalmud.Catalog
/-! 50b:2–3. The flags mark that the slave is under the master and that he is the master’s own money. Each master lacks one of the two, so neither benefits from “a day or two”. The Tanna Rabbi Elazar is not named here. Rava reads “for he is his money” as money that is his alone; only then does the exemption apply. -/
namespace Talmud.MoneyThatIsHisAlone
open Catalog

def paragraph2 : List String := ["רבי", "אלעזר", "אומר", "שניהם", "אינן", "בדין", "יום", "או", "יומים", "זה", "לפי", "שאינו", "תחתיו", "וזה", "לפי", "שאינו", "כספו"]
def paragraph3 : List String := ["ואמר", "רבא", "מאי", "טעמא", "דרבי", "אלעזר", "אמר", "קרא", "(שמות", "כא,", "כא)", "לא", "יוקם", "כי", "כספו", "הוא", "כספו", "המיוחד", "לו:"]

def words : List String := paragraph2 ++ paragraph3
abbrev dayOrTwo (underHim hisAloneMoney : Bool) : Bool := underHim && hisAloneMoney

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 17).take 2 = ["ואמר", "רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 6 = ["שניהם", "אינן", "בדין", "יום", "או", "יומים"]) ∧
    (dayOrTwo true false = false ∧ dayOrTwo false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (u : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 30).take 5 = ["כי", "כספו", "הוא", "כספו", "המיוחד"]) ∧
    (dayOrTwo true true = true ∧ dayOrTwo u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.MoneyThatIsHisAlone
