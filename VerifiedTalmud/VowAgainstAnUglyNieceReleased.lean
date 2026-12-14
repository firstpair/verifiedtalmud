import VerifiedTalmud.Catalog
/-! 66a:12–13. The first flag says the vow named a flaw, the second that she actually had it. The vow is void from the start because it rested on an error, not because she changed. The first flag records his answer that he had not vowed against this woman, the second that she had been beautified in Rabbi Yishmael’s house. Both facts together show the vow was made in error. -/
namespace Talmud.VowAgainstAnUglyNieceReleased
open Catalog

def paragraph12 : List String := ["קונם", "שאני", "נושא", "את", "פלונית", "כעורה", "והרי", "היא", "נאה", "שחורה", "והרי", "היא", "לבנה", "קצרה", "והרי", "היא", "ארוכה", "מותר", "בה", "לא", "מפני", "שהיא", "כעורה", "ונעשת", "נאה", "שחורה", "ונעשת", "לבנה", "קצרה", "ונעשת", "ארוכה", "אלא", "שהנדר", "טעות"]
def paragraph13 : List String := ["ומעשה", "באחד", "שנדר", "מבת", "אחותו", "הנייה", "והכניסוה", "לבית", "ר'", "ישמעאל", "וייפוה", "אמר", "לו", "ר'", "ישמעאל", "בני", "מזו", "נדרת", "אמר", "לו", "לאו", "והתירה", "ר'", "ישמעאל"]

def words : List String := paragraph12 ++ paragraph13
abbrev vowInError (claimedFlaw actuallyFlawed : Bool) := claimedFlaw && !actuallyFlawed
abbrev releasedByAnswer (deniesThisOne beautified : Bool) := deniesThisOne && beautified

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 45).take 7 = ["אמר", "לו", "ר'", "ישמעאל", "בני", "מזו", "נדרת"]) else
  false

theorem textualCase (c a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 31).take 3 = ["אלא", "שהנדר", "טעות"]) ∧
    (vowInError c a = true ↔ c = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem consequence (d b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 52).take 4 = ["אמר", "לו", "לאו", "והתירה"]) ∧
    (releasedByAnswer d b = true ↔ d = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> decide

end Talmud.VowAgainstAnUglyNieceReleased
