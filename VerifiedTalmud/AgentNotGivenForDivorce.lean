import VerifiedTalmud.Catalog
/-! 29b:10–12. The first flag records that the agent was himself empowered to divorce; the second that he was prevented from going. An agent told only to deliver the bill to Abba bar Minyumi fails the first. The flags record that he named Abba bar Minyumi and that he added “and not you”. He said only the first, so in one version Rava calls the overturning a mistake. -/
namespace Talmud.AgentNotGivenForDivorce
open Catalog

def paragraph10 : List String := ["אמר", "להו", "רב", "ספרא", "והא", "שליח", "שלא", "ניתן", "לגירושין", "הוא", "איכסופו"]
def paragraph11 : List String := ["אמר", "רבא", "קפחינהו", "רב", "ספרא", "לתלתא", "רבנן", "סמוכי", "א\"ר", "אשי", "במאי", "קפחינהו", "מי", "קאמר", "ליה", "אבא", "בר", "מניומי", "ולא", "את"]
def paragraph12 : List String := ["איכא", "דאמרי", "אמר", "רבא", "קפחינהו", "רב", "ספרא", "לתלתא", "רבנן", "סמוכי", "בטעותא", "א\"ר", "אשי", "מאי", "טעותא", "מאי", "קא", "אמר", "ליה", "אבא", "בר", "מניומי", "ולא", "את"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev mayAppoint (givenForDivorce illOrDelayed : Bool) := givenForDivorce && illOrDelayed
abbrev excluded (namedAbba saidNotYou : Bool) := namedAbba && saidNotYou

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 2).take 2 = ["רב", "ספרא"]) else
  if p = «rava» then decide ((words.drop 11).take 3 = ["אמר", "רבא", "קפחינהו"]) else
  if p = «rav-ashi» then decide ((words.drop 20).take 3 = ["אשי", "במאי", "קפחינהו"]) else
  if p = «abba-b-marta» then decide ((words.drop 26).take 5 = ["אבא", "בר", "מניומי", "ולא", "את"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «abba-b-marta» = true ∧
     (words.drop 4).take 6 = ["והא", "שליח", "שלא", "ניתן", "לגירושין", "הוא"]) ∧
    (mayAppoint false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «abba-b-marta» = true ∧
     (words.drop 23).take 8 = ["מי", "קאמר", "ליה", "אבא", "בר", "מניומי", "ולא", "את"]) ∧
    (excluded true n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.AgentNotGivenForDivorce
