import VerifiedTalmud.Catalog
/-! 7b:10–12. The flags say the payment is the best of its kind, that it is paid in land, and that the land is his best land. Rava rules that whatever he gives must be the best of that kind. The verse speaks of the best of his field, which suggests that payment in land must be from his best land, whatever the quality of other goods. -/
namespace Talmud.PayingFromTheBestOfItsKind
open Catalog

def paragraph10 : List String := ["מכל", "מקום", "קשיא"]
def paragraph11 : List String := ["אמר", "רבא", "כל", "דיהיב", "ליה", "ממיטב", "ליתיב", "ליה"]
def paragraph12 : List String := ["והא", "מיטב", "שדהו", "כתיב"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev acceptablePayment (bestOfKind isLand bestLand : Bool) : Bool := if isLand then bestLand else bestOfKind

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 3 = ["אמר", "רבא", "כל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["כל", "דיהיב", "ליה", "ממיטב", "ליתיב", "ליה"]) ∧
    (acceptablePayment true false b = true ∧ acceptablePayment false false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 4 = ["והא", "מיטב", "שדהו", "כתיב"]) ∧
    (acceptablePayment k true true = true ∧ acceptablePayment k true false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PayingFromTheBestOfItsKind
