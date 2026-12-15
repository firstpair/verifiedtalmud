import VerifiedTalmud.Catalog
/-! 6a:1–4. Three: that he was not negligent, that he did not use the deposit, and that it is not in his possession; the count adds one for each. The first flag says the party is suspected about money, the second that the “since he is suspect on money he is suspect on oaths” inference applies. All three administer oaths to such a party, so the inference is not applied. -/
namespace Talmud.ThreeHalakhotWithoutMiggoOath
open Catalog

def paragraph1 : List String := ["ואלא", "הא", "דאמר", "רב", "נחמן", "משביעין", "אותו", "שבועת", "היסת", "נימא", "מיגו", "דחשיד", "אממונא", "חשיד", "אשבועתא"]
def paragraph2 : List String := ["ותו", "הא", "דתני", "רבי", "חייא", "שניהם", "נשבעין", "ונוטלין", "מבעה\"ב", "נימא", "מיגו", "דחשיד", "אממונא", "חשיד", "אשבועתא"]
def paragraph3 : List String := ["ותו", "הא", "דאמר", "רב", "ששת", "שלש", "שבועות", "משביעין", "אותו", "שבועה", "שלא", "פשעתי", "בה", "שבועה", "שלא", "שלחתי", "בה", "יד", "שבועה", "שאינה", "ברשותי", "נימא", "מיגו", "דחשיד", "אממונא", "חשיד", "אשבועתא"]
def paragraph4 : List String := ["אלא", "לא", "אמרינן", "מיגו", "דחשיד", "אממונא", "חשיד", "אשבועתא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev baileeOaths (negligence misuse possession : Nat) : Nat := negligence + misuse + possession
abbrev suspectedOnOath (suspectOnMoney miggoApplies : Bool) : Bool := suspectOnMoney && miggoApplies

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 3 = ["דאמר", "רב", "נחמן"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 17).take 3 = ["דתני", "רבי", "חייא"]) else
  if p = «rav-sheshet» then decide ((words.drop 32).take 3 = ["דאמר", "רב", "ששת"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 35).take 4 = ["שלש", "שבועות", "משביעין", "אותו"]) ∧
    (baileeOaths 1 1 1 = 3 ∧ baileeOaths 1 m 1 = 2 + m) := by
  refine ⟨by decide, ?_⟩
  unfold baileeOaths
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 57).take 8 = ["אלא", "לא", "אמרינן", "מיגו", "דחשיד", "אממונא", "חשיד", "אשבועתא"]) ∧
    (suspectedOnOath s false = false ∧ suspectedOnOath true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThreeHalakhotWithoutMiggoOath
