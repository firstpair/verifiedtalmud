import VerifiedTalmud.Catalog
/-! 134b:22. Count two permitted and two excluded dressings. The resolution separates new rags from old. Which kind heals is not assigned here. -/
namespace Talmud.WoundDressingsList
open Catalog

def words : List String := ["תנו", "רבנן", "נותנין", "על", "גבי", "המכה", "מוך", "יבש", "וספוג", "יבש", "אבל", "לא", "גמי", "יבש", "ולא", "כתיתין", "יבשין", "קשיא", "כתיתין", "אכתיתין", "לא", "קשיא", "הא", "בחדתי", "הא", "בעתיקי", "אמר", "אביי", "שמע", "מינה", "הני", "כתיתין", "מסו:"]

abbrev kind (new : Bool) := new

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 27).take 1 = ["אביי"]) else
  false

theorem textualCase (p f : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 11 = ["מוך", "יבש", "וספוג", "יבש", "אבל", "לא", "גמי", "יבש", "ולא", "כתיתין", "יבשין"]) ∧
    (p = 2 → f = 2 → p + f = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 22).take 4 = ["הא", "בחדתי", "הא", "בעתיקי"]) ∧
    (kind a ≠ kind b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WoundDressingsList
