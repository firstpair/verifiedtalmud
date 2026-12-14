import VerifiedTalmud.Catalog
/-! 78b:10–12. Only to divorce and not to other matters; Rabbi Abba objects from betrothal and from a debt. If it lands closer to the creditor the debtor is free; closer to the debtor he is liable; halfway they divide. The flags mark landing near each one. -/
namespace Talmud.ThrowMeMyDebtAndTheHalfway
open Catalog

def paragraph10 : List String := ["וכן", "לענין", "קדושין:", "אמר", "ר'", "אסי", "אמר", "ר'", "יוחנן", "לגיטין", "אמרו", "ולא", "לדבר", "אחר"]
def paragraph11 : List String := ["איתיביה", "רבי", "אבא", "לר'", "אסי", "וכן", "לענין", "קדושין", "שאני", "התם", "דכתיב", "(דברים", "כד,", "ב)", "ויצאה", "והיתה"]
def paragraph12 : List String := ["איתיביה", "וכן", "לענין", "החוב", "זרוק", "לי", "חובי", "וזרקו", "לו", "קרוב", "למלוה", "זכה", "הלוה", "קרוב", "ללוה", "הלוה", "חייב", "מחצה", "על", "מחצה", "שניהם", "יחלוקו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev debtorAcquits (nearLender nearBorrower : Bool) := nearLender && !nearBorrower

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 5).take 3 = ["אסי", "אמר", "ר'"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 4 = ["אמר", "ר'", "יוחנן", "לגיטין"]) else
  if p = «rabbi-abba» then decide ((words.drop 15).take 3 = ["רבי", "אבא", "לר'"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 9).take 5 = ["לגיטין", "אמרו", "ולא", "לדבר", "אחר"]) ∧
    (debtorAcquits false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 39).take 4 = ["קרוב", "למלוה", "זכה", "הלוה"]) ∧
    (debtorAcquits true false = true ∧ debtorAcquits l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ThrowMeMyDebtAndTheHalfway
