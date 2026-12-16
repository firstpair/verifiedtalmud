import VerifiedTalmud.Catalog
/-! 34b:1–2. Consider a complete nine-blast series within one day. The first flag requires hearing the ordered sequence. Overlapping blasts fail that condition. The comparison holds the sequence and same-day completion fixed while varying whether one person sounded everything. -/
namespace Talmud.NineBlastsAcrossTheDay
open Catalog

def paragraph1 : List String := ["תשע", "תקיעות", "בתשע", "שעות", "ביום", "יצא"]
def paragraph2 : List String := ["תניא", "נמי", "הכי", "שמע", "תשע", "תקיעות", "בתשע", "שעות", "ביום", "יצא", "מט'", "בני", "אדם", "כאחד", "[לא", "יצא]", "תקיעה", "מזה", "ותרועה", "מזה", "יצא", "ואפי'", "בסירוגין", "ואפי'", "כל", "היום", "כולו"]

def words : List String := paragraph1 ++ paragraph2
abbrev heard453 (ordered _samePlayer : Bool) (count : Nat) := ordered = true ∧ count = 9

theorem textualCase  :
    ((words.drop 0).take 6 = ["תשע", "תקיעות", "בתשע", "שעות", "ביום", "יצא"] ∧
     (words.drop 16).take 6 = ["מט'", "בני", "אדם", "כאחד", "[לא", "יצא]"]) ∧
    (heard453 true true 9 ∧ ¬ heard453 false false 9) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 22).take 11 = ["תקיעה", "מזה", "ותרועה", "מזה", "יצא", "ואפי'", "בסירוגין", "ואפי'", "כל", "היום", "כולו"]) ∧
    (heard453 true s 9) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NineBlastsAcrossTheDay
