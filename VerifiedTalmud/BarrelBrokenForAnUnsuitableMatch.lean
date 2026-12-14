import VerifiedTalmud.Catalog
/-! 28b:13. The first flag marks a brother marrying a woman unsuited to him and the second the family acting. They break a barrel of fruit in the square only in that case. The first flag marks the unsuitable marriage and the second offspring from it; the fear is that his offspring mix with theirs. -/
namespace Talmud.BarrelBrokenForAnUnsuitableMatch
open Catalog

def words : List String := ["מאי", "קצצה", "דתנו", "רבנן", "כיצד", "קצצה", "אחד", "מן", "האחין", "שנשא", "אשה", "שאינה", "הוגנת", "לו", "באין", "בני", "משפחה", "ומביאין", "חבית", "מליאה", "פירות", "ושוברין", "אותה", "באמצע", "רחבה", "ואומרים", "אחינו", "בית", "ישראל", "שמעו", "אחינו", "פלוני", "נשא", "אשה", "שאינה", "הוגנת", "לו", "ומתייראים", "אנו", "שמא", "יתערב", "זרעו", "בזרעינו", "בואו", "וקחו", "לכם", "דוגמא", "לדורות", "שלא", "יתערב", "זרעו", "בזרעינו", "וזו", "היא", "קצצה", "שהתינוק", "נאמן", "להעיד", "עליה:"]

abbrev ketzatza (unsuitableWife familyActs : Bool) := unsuitableWife && familyActs
abbrev fearMixing (unsuitableWife hasOffspring : Bool) := unsuitableWife && hasOffspring

theorem textualCase (u f : Bool) :
    ((words.drop 9).take 5 = ["שנשא", "אשה", "שאינה", "הוגנת", "לו"]) ∧
    (ketzatza u f = true ↔ u = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases f <;> decide

theorem consequence (o : Bool) :
    ((words.drop 39).take 4 = ["שמא", "יתערב", "זרעו", "בזרעינו"]) ∧
    (fearMixing true o = o ∧ fearMixing false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BarrelBrokenForAnUnsuitableMatch
