import VerifiedTalmud.Catalog
/-! 30b:16–17. Count a man and a woman as one each. The second flag is whether she is married, so that another’s authority is over her. Rav Idi bar Avin, who transmits it, is left unlinked because the catalog has two of that name. -/
namespace Talmud.FearOfParentsAfterDivorce
open Catalog

def paragraph16 : List String := ["אמר", "רב", "יהודה", "הכי", "קאמר", "כל", "מצות", "האב", "המוטלת", "על", "הבן", "לעשות", "לאביו", "אחד", "אנשים", "ואחד", "נשים", "חייבין", "תנינא", "להא", "דת\"ר", "איש", "אין", "לי", "אלא", "איש", "אשה", "מנין", "כשהוא", "אומר", "תיראו", "הרי", "כאן", "שנים"]
def paragraph17 : List String := ["א\"כ", "מה", "ת\"ל", "איש", "איש", "סיפק", "בידו", "לעשות", "אשה", "אין", "סיפק", "בידה", "לעשות", "מפני", "שרשות", "אחרים", "עליה", "אמר", "רב", "אידי", "בר", "אבין", "אמר", "רב", "נתגרשה", "שניהם", "שוים"]

def words : List String := paragraph16 ++ paragraph17
abbrev able (woman married : Bool) := !woman || !married

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 55).take 3 = ["אבין", "אמר", "רב"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 31).take 3 = ["הרי", "כאן", "שנים"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 58).take 3 = ["נתגרשה", "שניהם", "שוים"]) ∧
    (able true m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FearOfParentsAfterDivorce
