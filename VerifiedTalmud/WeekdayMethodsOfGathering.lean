import VerifiedTalmud.Catalog
/-! 143b:2. Soaking up wine and gathering oil by hand both count here as weekday practices. Represent the five expressly discussed methods. Picking up a little fruit at a time for immediate eating is the sole exception among these methods. Merely using a hand does not establish the exception. -/
namespace Talmud.WeekdayMethodsOfGathering
open Catalog

def words : List String := ["גמ׳", "תנא", "לא", "יספוג", "ביין", "ולא", "יטפח", "בשמן", "שלא", "יעשה", "כדרך", "שהוא", "עושה", "בחול", "ת\"ר", "נתפזרו", "לו", "פירות", "בחצר", "מלקט", "על", "יד", "על", "יד", "ואוכל", "אבל", "לא", "לתוך", "הסל", "ולא", "לתוך", "הקופה", "שלא", "יעשה", "כדרך", "שהוא", "עושה", "בחול:"]

inductive Method883 where | spongeWine | scoopOil | handToMouth | basket | box deriving DecidableEq
open Method883
abbrev weekday883 (m : Method883) := m ∈ [spongeWine, scoopOil, basket, box]

theorem textualCase  :
    ((words.drop 2).take 6 = ["לא", "יספוג", "ביין", "ולא", "יטפח", "בשמן"] ∧
     (words.drop 8).take 6 = ["שלא", "יעשה", "כדרך", "שהוא", "עושה", "בחול"]) ∧
    (weekday883 spongeWine ∧ weekday883 scoopOil) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Method883) :
    ((words.drop 19).take 13 = ["מלקט", "על", "יד", "על", "יד", "ואוכל", "אבל", "לא", "לתוך", "הסל", "ולא", "לתוך", "הקופה"]) ∧
    (¬ weekday883 m ↔ m = handToMouth) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WeekdayMethodsOfGathering
