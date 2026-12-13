import VerifiedTalmud.Catalog
/-! 16a:6. Abaye reads the oath with the preceding response. -/
namespace Talmud.ReinforcedOath
open Catalog

def words : List String := ["אמר", "אביי", "שאוכל", "שתי", "לשונות", "משמע", "היו", "מסרבין", "בו", "לאכול", "ואמר", "אכילנא", "אכילנא", "ותו", "שבועה", "שאוכל", "דאכילנא", "משמע", "אבל", "אמר", "לא", "אכילנא", "לא", "אכילנא", "ותו", "אמר", "שבועה", "שאוכל", "דלא", "אכילנא", "קאמר"]

def setting (p : Person) (yes : Bool) : List String :=
  if p = «abaye» then if yes then (words.drop 11).take 2 else (words.drop 20).take 4 else []
def vow (yes : Bool) := (words.drop (if yes then 14 else 26)).take 2
def positive (p : Person) (yes : Bool) := decide ("לא" ∉ setting p yes)
theorem identical (b : Bool) : vow b = ["שבועה","שאוכל"] ∧ setting «abaye» b =
    (if b then ["אכילנא","אכילנא"] else ["לא","אכילנא","לא","אכילנא"]) := by cases b <;> decide
theorem insufficient : ¬ ∃ f : List String → Bool, ∀ b, f (vow b) = positive «abaye» b := by
  rintro ⟨f,h⟩
  have e : positive «abaye» true = positive «abaye» false := (h true).symm.trans (h false)
  exact (by decide : positive «abaye» true ≠ positive «abaye» false) e
theorem context (b : Bool) : positive «abaye» b = b := by cases b <;> decide

end Talmud.ReinforcedOath
