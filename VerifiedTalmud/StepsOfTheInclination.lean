import VerifiedTalmud.Catalog
/-! 13b:2. Ruling 1 is that he is to be placed under a ban. Ruling 2 is that he is called a transgressor. Count today’s demand, tomorrow’s, and the next. -/
namespace Talmud.StepsOfTheInclination
open Catalog

def words : List String := ["אמר", "רב", "המקשה", "עצמו", "לדעת", "יהא", "בנדוי", "ולימא", "אסור", "דקמגרי", "יצה\"ר", "אנפשיה", "ורבי", "אמי", "אמר", "נקרא", "עבריין", "שכך", "אומנתו", "של", "יצר", "הרע", "היום", "אומר", "לו", "עשה", "כך", "ולמחר", "אומר", "לו", "עשה", "כך", "ולמחר", "אומר", "לו", "לך", "עבוד", "עבודת", "כוכבים", "והולך", "ועובד"]

abbrev ruling (p : Person) : Option Nat := if p = «rav» then some 1 else if p = «rabbi-ammi» then some 2 else none

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "המקשה"]) else
  if p = «rabbi-ammi» then decide ((words.drop 13).take 1 = ["אמי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 5).take 2 = ["יהא", "בנדוי"] ∧
     (words.drop 15).take 2 = ["נקרא", "עבריין"]) ∧
    (ruling «rav» = some 1 ∧ ruling «rabbi-ammi» = some 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 32).take 7 = ["ולמחר", "אומר", "לו", "לך", "עבוד", "עבודת", "כוכבים"]) ∧
    (a = 1 → b = a + 1 → c = b + 1 → c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.StepsOfTheInclination
