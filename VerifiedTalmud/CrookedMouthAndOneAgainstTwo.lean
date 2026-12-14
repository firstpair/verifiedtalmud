import VerifiedTalmud.Catalog
/-! 22b:6–7. The flags mark two witnesses against one and Rav Asi’s concern for “a crooked mouth”. Though the testimony favours her, she should not remarry at the outset. Both testify that she was married, and the one who says she was divorced is a single witness against two. -/
namespace Talmud.CrookedMouthAndOneAgainstTwo
open Catalog

def paragraph6 : List String := ["אי", "הכי", "אפי'", "לכתחלה", "נמי", "משום", "דרב", "אסי", "דא\"ר", "אסי", "(משלי", "ד,", "כד)", "הסר", "ממך", "עקשות", "פה", "ולזות", "שפתים", "הרחק", "ממך"]
def paragraph7 : List String := ["סיפא", "עד", "אחד", "אומר", "נתגרשה", "ועד", "אחד", "אומר", "לא", "נתגרשה", "תרוייהו", "באשת", "איש", "קמסהדי", "והאי", "דקאמר", "נתגרשה", "הוה", "ליה", "חד", "ואין", "דבריו", "של", "אחד", "במקום", "שנים"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayRemarryAtFirst (twoAgainstOne crookedMouth : Bool) := twoAgainstOne && !crookedMouth
abbrev outweighed (single pair : Nat) : Bool := single < pair

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 6).take 2 = ["דרב", "אסי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 13).take 4 = ["הסר", "ממך", "עקשות", "פה"]) ∧
    (mayRemarryAtFirst true true = false ∧ mayRemarryAtFirst t false = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-assi» = true ∧
     (words.drop 41).take 6 = ["ואין", "דבריו", "של", "אחד", "במקום", "שנים"]) ∧
    (outweighed 1 2 = true ∧ outweighed 2 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CrookedMouthAndOneAgainstTwo
