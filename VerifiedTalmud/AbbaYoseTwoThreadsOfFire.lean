import VerifiedTalmud.Catalog
/-! 52a:16–17. Two threads came out and split into four; the four were divided between the two men, two to each. The verse says it consumed “them” and not their garments, supporting burning from within. The first flag marks the clothes, the second burning from inside. -/
namespace Talmud.AbbaYoseTwoThreadsOfFire
open Catalog

def paragraph16 : List String := ["ואידך", "ההוא", "שריפה", "ממש", "הואי", "ומאי", "דכתיב", "וימותו", "דאתחיל", "בהו", "מגואי", "כעין", "מיתה", "דתניא", "אבא", "יוסי", "בן", "דוסתאי", "אומר", "שני", "חוטין", "של", "אש", "יצאו", "מבית", "קודש", "הקדשים", "ונחלקו", "לארבע", "ונכנסו", "שנים", "בחוטמו", "של", "זה", "ושנים", "בחוטמו", "של", "זה", "ושרפום"]
def paragraph17 : List String := ["והכתיב", "(ויקרא", "י,", "ב)", "ותאכל", "אותם", "אותם", "ולא", "בגדיהם"]

def words : List String := paragraph16 ++ paragraph17
abbrev strands (threads : Nat) : Nat := threads * 2
abbrev consumed (isClothes inside : Bool) : Bool := !isClothes && inside

def inPassage (p : Person) : Bool :=
  if p = «abba-yose-b-dostai» then decide ((words.drop 14).take 4 = ["אבא", "יוסי", "בן", "דוסתאי"]) else
  false

theorem textualCase  :
    (inPassage «abba-yose-b-dostai» = true ∧
     (words.drop 19).take 4 = ["שני", "חוטין", "של", "אש"]) ∧
    (strands 2 = 4 ∧ strands 2 / 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «abba-yose-b-dostai» = true ∧
     (words.drop 45).take 3 = ["אותם", "ולא", "בגדיהם"]) ∧
    (consumed true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.AbbaYoseTwoThreadsOfFire
