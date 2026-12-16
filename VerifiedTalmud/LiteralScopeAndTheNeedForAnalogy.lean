import VerifiedTalmud.Catalog
/-! 54a:1–2. The baraita supporting Rava first limits the subject to an adult. Retain that restriction across both readings of the family category. The two predicates compare the literal category of the father’s wife to the proposed extension to the mother. For an adult the difference is exactly the mother outside that literal category. -/
namespace Talmud.LiteralScopeAndTheNeedForAnalogy
open Catalog

def paragraph1 : List String := ["תניא", "כוותיה", "דרבא", "(ויקרא", "כ,", "יא)", "איש", "פרט", "לקטן"]
def paragraph2 : List String := ["(ויקרא", "כ,", "יא)", "אשר", "ישכב", "את", "אשת", "אביו", "משמע", "בין", "אשת", "אביו", "שהיא", "אמו", "ובין", "אשת", "אביו", "שלא", "אמו", "אמו", "שאינה", "אשת", "אביו", "מניין", "ת\"ל", "(ויקרא", "כ,", "יא)", "ערות", "אביו", "גלה", "מופנה", "להקיש", "ולדון", "ממנו", "גזרה", "שוה"]

def words : List String := paragraph1 ++ paragraph2
abbrev literal120 (adult wife : Bool) := adult && wife
abbrev extended120 (adult wife mother : Bool) := adult && (wife || mother)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["דרבא"]) else
  false

theorem textualCase (w m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["תניא", "כוותיה", "דרבא"] ∧
     (words.drop 6).take 3 = ["איש", "פרט", "לקטן"]) ∧
    (literal120 false w = false ∧ extended120 false w m = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases m <;> decide

theorem consequence (w m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 10 = ["בין", "אשת", "אביו", "שהיא", "אמו", "ובין", "אשת", "אביו", "שלא", "אמו"] ∧
     (words.drop 28).take 5 = ["אמו", "שאינה", "אשת", "אביו", "מניין"] ∧
     (words.drop 40).take 6 = ["מופנה", "להקיש", "ולדון", "ממנו", "גזרה", "שוה"]) ∧
    (literal120 true w ≠ extended120 true w m ↔ w = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases m <;> decide

end Talmud.LiteralScopeAndTheNeedForAnalogy
