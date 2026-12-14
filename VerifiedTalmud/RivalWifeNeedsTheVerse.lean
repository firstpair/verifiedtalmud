import VerifiedTalmud.Catalog
/-! 8a:9–11. The first flag marks a forbidden relative herself, the second her rival wife. A positive mitzva does not override a prohibition carrying karet, so the forbidden relative is excluded without a verse. The baraita mentions her only because of her rival wife, for whom the verse is needed. -/
namespace Talmud.RivalWifeNeedsTheVerse
open Catalog

def paragraph9 : List String := ["רבא", "אמר", "ערוה", "לא", "צריכא", "קרא", "דאין", "עשה", "דוחה", "לא", "תעשה", "שיש", "בו", "כרת", "כי", "איצטריך", "קרא", "למיסר", "צרה"]
def paragraph10 : List String := ["וערוה", "לא", "צריכא", "קרא", "והא", "תניא", "אין", "לי", "אלא", "היא"]
def paragraph11 : List String := ["משום", "צרתה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev needsVerse (forbiddenRelative rival : Bool) := rival && !forbiddenRelative

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמר", "ערוה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 8 = ["דאין", "עשה", "דוחה", "לא", "תעשה", "שיש", "בו", "כרת"]) ∧
    (needsVerse true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 29).take 2 = ["משום", "צרתה"]) ∧
    (needsVerse false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RivalWifeNeedsTheVerse
