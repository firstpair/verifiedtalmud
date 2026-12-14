import VerifiedTalmud.Catalog
/-! 20b:9–10. The first flag marks a time-bound positive mitzva, the second that it is tied to a prohibition (“observe”), the third that the one obligated is a woman. Like “remember” and “observe”, they were said in one utterance; men are bound in every case. Whoever is bound by “observe” is bound by “remember”; women keep the Shabbat prohibitions, so they recite kiddush although it is time-bound. The author is written רב אדא בר אהבה and is not named, since the catalog has two of that name. -/
namespace Talmud.RememberAndObserveTogether
open Catalog

def paragraph9 : List String := ["מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא", "ומאי", "דבר", "אחד", "הן", "דבדיבור", "אחד", "נאמרו", "כדתניא", "(שמות", "כ,", "ח)", "זכור", "(דברים", "ה,", "יא)", "ושמור", "בדיבור", "אחד", "נאמרו", "מה", "שאין", "יכול", "הפה", "לדבר", "ומה", "שאין", "האוזן", "יכול", "לשמוע"]
def paragraph10 : List String := ["בשלמא", "התם", "בדיבור", "אחד", "נאמרו", "כדרב", "אדא", "בר", "אהבה", "דאמר", "רב", "אדא", "בר", "אהבה", "נשים", "חייבות", "בקידוש", "היום", "דבר", "תורה", "דאמר", "קרא", "זכור", "ושמור", "כל", "שישנו", "בשמירה", "ישנו", "בזכירה", "והני", "נשי", "הואיל", "ואיתנהו", "בשמירה", "איתנהו", "נמי", "בזכירה", "אלא", "הכא", "למאי", "הלכתא", "מיבעי", "ליה"]

def words : List String := paragraph9 ++ paragraph10
abbrev obligated (timeBound linkedToObserve woman : Bool) := !woman || !timeBound || linkedToObserve

theorem textualCase (t l : Bool) :
    ((words.drop 21).take 4 = ["ושמור", "בדיבור", "אחד", "נאמרו"]) ∧
    (obligated t l false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases l <;> decide

theorem consequence (l : Bool) :
    ((words.drop 59).take 5 = ["כל", "שישנו", "בשמירה", "ישנו", "בזכירה"]) ∧
    (obligated true l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RememberAndObserveTogether
