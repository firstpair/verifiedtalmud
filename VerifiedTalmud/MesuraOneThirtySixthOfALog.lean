import VerifiedTalmud.Catalog
/-! 89b:8–9. The first flag says he hides his weights, the second that he hides them in salt, which makes them heavier. That is forbidden. A mesura is one thirty-sixth of a log, and the Torah is still strict about it; all the more about larger measures. -/
namespace Talmud.MesuraOneThirtySixthOfALog
open Catalog

def paragraph8 : List String := ["ת\"ר", "(ויקרא", "יט,", "לה)", "לא", "תעשו", "עול", "במשפט", "במדה", "במשקל", "ובמשורה", "במדה", "זו", "מדידת", "קרקע", "שלא", "ימדוד", "לאחד", "בימות", "החמה", "ולאחד", "בימות", "הגשמים", "במשקל", "שלא", "יטמין", "משקלותיו", "במלח", "במשורה", "שלא", "ירתיח"]
def paragraph9 : List String := ["וק\"ו", "ומה", "משורה", "שהיא", "אחד", "משלשים", "וששה", "בלוג", "הקפידה", "עליו", "תורה", "ק\"ו", "להין", "וחצי", "הין", "ושלישית", "ההין", "ורביעית", "ההין", "ולוג", "וחצי", "לוג", "ורביעית", "וחצי", "תומן", "ועוכלא"]

def words : List String := paragraph8 ++ paragraph9
abbrev fair (hidesWeights inSalt : Bool) : Bool := !(hidesWeights && inSalt)
abbrev mesurot (logs : Nat) : Nat := 36 * logs

theorem textualCase (s : Bool) :
    ((words.drop 23).take 5 = ["במשקל", "שלא", "יטמין", "משקלותיו", "במלח"]) ∧
    (fair true true = false ∧ fair false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 34).take 5 = ["שהיא", "אחד", "משלשים", "וששה", "בלוג"]) ∧
    (mesurot 1 = 36 ∧ mesurot 2 = 72) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MesuraOneThirtySixthOfALog
