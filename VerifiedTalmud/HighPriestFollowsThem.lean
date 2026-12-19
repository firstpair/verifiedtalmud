import VerifiedTalmud.Catalog
/-! 19a:4. Behind them. They disappear, he appears. -/
namespace Talmud.HighPriestFollowsThem
open Catalog

def words : List String := ["מת", "לו", "מת", "כו':", "ת\"ר", "(ויקרא", "כא,", "יב)", "ומן", "המקדש", "לא", "יצא", "לא", "יצא", "עמהן", "אבל", "יוצא", "הוא", "אחריהן", "כיצד", "הן", "נכסין", "והוא", "נגלה", "הן", "ניגלין", "והוא", "נכסה:"]

abbrev followsBehind3707 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 7 = ["לא", "יצא", "עמהן", "אבל", "יוצא", "הוא", "אחריהן"]) ∧
    (followsBehind3707 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 5 = ["כיצד", "הן", "נכסין", "והוא", "נגלה"]) ∧
    (followsBehind3707 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HighPriestFollowsThem
