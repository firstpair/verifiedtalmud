import VerifiedTalmud.Catalog
/-! 46a:9–10. The first flag marks a rabbinic commandment. A verse that grounds obedience to the Sages is needed, and two are offered, one of them by Rav Naḥman bar Yitzḥak. If the commandment applies on each of the seven days the blessing is said seven times, and otherwise once. -/
namespace Talmud.CommandedByRabbinicLaw
open Catalog

def paragraph9 : List String := ["ומאי", "מברך", "ברוך", "אשר", "קדשנו", "במצותיו", "וצונו", "להדליק", "נר", "(של)", "חנוכה", "והיכן", "צונו", "מלא", "תסור", "ורב", "נחמן", "בר", "יצחק", "אמר", "(דברים", "לב,", "ז)", "שאל", "אביך", "ויגדך"]
def paragraph10 : List String := ["(מאי", "ממעט", "זמן", "אימא", "ממעט", "נס", "נס", "כל", "יומא", "איתיה)", "רב", "נחמן", "בר", "יצחק", "מתני", "לה", "בהדיא", "אמר", "רב", "כל", "שבעה", "מצות", "לולב"]

def words : List String := paragraph9 ++ paragraph10
abbrev maySayCommanded (rabbinic hasVerse : Bool) := !rabbinic || hasVerse
abbrev lulavBlessings (days : Nat) (eachDay : Bool) : Nat := if eachDay then days else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 36).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav» then decide ((words.drop 43).take 3 = ["אמר", "רב", "כל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 4 = ["והיכן", "צונו", "מלא", "תסור"]) ∧
    (maySayCommanded true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     (words.drop 45).take 4 = ["כל", "שבעה", "מצות", "לולב"]) ∧
    (lulavBlessings 7 true = 7 ∧ lulavBlessings 7 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CommandedByRabbinicLaw
