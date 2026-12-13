import VerifiedTalmud.Catalog
/-! 19a:6. The rule and its application after Passover. -/
namespace Talmud.OffspringFollowsSurplus
open Catalog

def words : List String := ["אביי", "אמר", "לא", "פליג", "מידי", "דגמירי", "למקום", "שהמותר", "הולך", "הולד", "הולך", "לאחר", "הפסח", "דמותר", "קרב", "שלמים", "ולד", "נמי", "קרב", "שלמים"]

def destination (p : Person) (child : Bool) :=
  if p = «abaye» then (words.drop (if child then 18 else 14)).take 2 else []
theorem same (c : Bool) : destination «abaye» c = ["קרב","שלמים"] ∧ words[8]? = words[10]? := by cases c <;> decide
theorem sourceLost : ¬ ∃ f : List String → Bool, ∀ c, f (destination «abaye» c) = c := by
  rintro ⟨f,h⟩
  have e : true = false := (h true).symm.trans ((congrArg f ((same true).1.trans (same false).1.symm)).trans (h false))
  contradiction

end Talmud.OffspringFollowsSurplus
