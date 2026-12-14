import VerifiedTalmud.Catalog
/-! 3b:2–3. The number names the intended purpose: 0 the offering itself, 1 another meal offering, 2 an animal offering. Rava validates intent for another meal offering and not intent for an animal offering. The flags record whether the offering is a meal offering and whether the intended offering is one. “This is the law of the meal offering” gives one law to all meal offerings and does not mention animal offerings. -/
namespace Talmud.HandfulForAnotherOffering
open Catalog

def paragraph2 : List String := ["רבא", "אמר", "ל\"ק", "כאן", "בקומץ", "מנחה", "לשום", "מנחה", "כאן", "בקומץ", "מנחה", "לשום", "זבח"]
def paragraph3 : List String := ["מנחה", "לשום", "מנחה", "(ויקרא", "ו,", "ז)", "וזאת", "תורת", "המנחה", "תורה", "אחת", "לכל", "המנחות", "מנחה", "לשום", "זבח", "וזאת", "תורת", "המנחה", "וזבח", "לא", "כתיב"]

def words : List String := paragraph2 ++ paragraph3
abbrev validTarget (target : Nat) : Bool := target != 2
abbrev oneLaw (fromMeal toMeal : Bool) := fromMeal && toMeal

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 3).take 10 = ["כאן", "בקומץ", "מנחה", "לשום", "מנחה", "כאן", "בקומץ", "מנחה", "לשום", "זבח"]) ∧
    (validTarget 0 = true ∧ validTarget 1 = true ∧ validTarget 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 4 = ["תורה", "אחת", "לכל", "המנחות"]) ∧
    (oneLaw true t = t ∧ oneLaw f false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

end Talmud.HandfulForAnotherOffering
