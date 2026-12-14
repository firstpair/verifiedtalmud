import VerifiedTalmud.Catalog
/-! 4b:1–4. To make him liable both for a lapse in awareness of the impurity and for a lapse in awareness of the Temple. Because he expounds amplifications and restrictions, as Rabbi Yehuda HaNasi also does; flags: that method of exposition and an oath about the past. -/
namespace Talmud.TwoLapsesAndPastOaths
open Catalog

def paragraph1 : List String := ["ונעלם", "מכלל", "דידע", "והוא", "ידע", "הרי", "כאן", "שתי", "ידיעות", "אם", "כן", "מה", "ת\"ל", "(ויקרא", "ה,", "ב)", "ונעלם", "ונעלם", "לחייב", "על", "העלם", "טומאה", "ועל", "העלם", "מקדש"]
def paragraph2 : List String := ["אשכחן", "בידיעות", "דאית", "ליה", "טעמיה", "דנפשיה", "שבועות", "דלית", "ליה", "טעמיה", "דנפשיה", "מנלן", "סברא", "הוא"]
def paragraph3 : List String := ["(לישנא", "אחרינא", "אשכחן", "בידיעות", "דסבר", "לה", "כר'", "ישמעאל", "בשבועות", "דסבר", "לה", "כר\"ע", "מנלן", "סברא", "הוא)"]
def paragraph4 : List String := ["ר\"ע", "מאי", "טעמא", "קא", "מחייב", "לשעבר", "דדריש", "ריבויי", "ומיעוטי", "רבי", "נמי", "דריש", "ריבויי", "ומיעוטי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev liableLapse (impurityLapse templeLapse : Bool) : Bool := impurityLapse || templeLapse
abbrev liablePast (expounds pastOath : Bool) : Bool := expounds && pastOath

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 54).take 3 = ["ר\"ע", "מאי", "טעמא"]) else
  if p = «rabi» then decide ((words.drop 63).take 3 = ["רבי", "נמי", "דריש"]) else
  false

theorem textualCase (t f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 16).take 9 = ["ונעלם", "ונעלם", "לחייב", "על", "העלם", "טומאה", "ועל", "העלם", "מקדש"]) ∧
    (liableLapse true t = true ∧ liableLapse f true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 57).take 6 = ["קא", "מחייב", "לשעבר", "דדריש", "ריבויי", "ומיעוטי"]) ∧
    (liablePast true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoLapsesAndPastOaths
