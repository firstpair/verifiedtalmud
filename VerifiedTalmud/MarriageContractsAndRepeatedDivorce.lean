import VerifiedTalmud.Catalog
/-! 89b:16–18. Restrict to one or two contracts and one or two divorce documents covering the stated marriages. Assume remarriage on the original terms unless a fresh contract is shown. Distinguish selection of a document from multiple collections. -/
namespace Talmud.MarriageContractsAndRepeatedDivorce
open Catalog

def paragraph16 : List String := ["מתני׳", "שני", "גיטין", "ושתי", "כתובות", "גובה", "שתי", "כתובות"]
def paragraph17 : List String := ["שתי", "כתובות", "וגט", "אחד", "או", "כתובה", "ושני", "גטין", "או", "כתובה", "וגט", "ומיתה", "אינה", "גובה", "אלא", "כתובה", "אחת", "שהמגרש", "את", "אשתו", "והחזירה", "ע\"מ", "כתובה", "הראשונה", "מחזירה:"]
def paragraph18 : List String := ["גמ׳", "אי", "בעיא", "בהאי", "גביא", "אי", "בעיא", "בהאי", "גביא"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev recoveries (contracts divorces : Nat) := min contracts divorces
abbrev afterReturn (newContract : Bool) : Nat := if newContract then 2 else 1

theorem textualCase (c d : Nat) :
    ((words.drop 1).take 7 = ["שני", "גיטין", "ושתי", "כתובות", "גובה", "שתי", "כתובות"] ∧
     (words.drop 8).take 8 = ["שתי", "כתובות", "וגט", "אחד", "או", "כתובה", "ושני", "גטין"]) ∧
    (1 ≤ c → c ≤ 2 → 1 ≤ d → d ≤ 2 → (recoveries c d = 2 ↔ c = 2 ∧ d = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold recoveries
  omega

theorem consequence (c : Bool) :
    ((words.drop 25).take 8 = ["שהמגרש", "את", "אשתו", "והחזירה", "ע\"מ", "כתובה", "הראשונה", "מחזירה:"] ∧
     (words.drop 34).take 8 = ["אי", "בעיא", "בהאי", "גביא", "אי", "בעיא", "בהאי", "גביא"]) ∧
    (recoveries (afterReturn c) 2 = 2 ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MarriageContractsAndRepeatedDivorce
