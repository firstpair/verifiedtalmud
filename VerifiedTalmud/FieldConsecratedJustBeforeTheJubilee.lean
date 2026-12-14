import VerifiedTalmud.Catalog
/-! 25b:11–13. Rami bar Ḥama’s suggestion as Rav Ḥisda states it: the verse about going out in the Jubilee follows the deduction clause, and with fewer than two years left there is nothing to deduct. Rav Ḥisda: the verse ties going out to the priests to “if he will not redeem”, and this field can be redeemed, so it goes out although no deduction applies. One year left is the example. -/
namespace Talmud.FieldConsecratedJustBeforeTheJubilee
open Catalog

def paragraph11 : List String := ["בעא", "מיניה", "רמי", "בר", "חמא", "מרב", "חסדא", "הקדישה", "פחות", "משתי", "שנים", "לפני", "היובל", "מהו", "שתצא", "לכהנים"]
def paragraph12 : List String := ["א\"ל", "מאי", "דעתיך", "(ויקרא", "כז,", "יח)", "ונגרע", "מערכך", "והיה", "השדה", "בצאתו", "ביובל", "דבת", "גירעון", "אין", "דלאו", "בת", "גירעון", "לא"]
def paragraph13 : List String := ["אדרבה", "אם", "לא", "יגאל", "השדה", "והיה", "השדה", "בצאתו", "ביובל", "והאי", "נמי", "בת", "גאולה", "היא:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev deductible (yearsLeft : Nat) : Bool := decide (2 ≤ yearsLeft)
abbrev redeemable (yearsLeft : Nat) : Bool := decide (0 ≤ yearsLeft)
abbrev goesToPriests (yearsLeft : Nat) : Bool := redeemable yearsLeft

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 5 = ["בעא", "מיניה", "רמי", "בר", "חמא"]) else
  if p = «rav-chisda» then decide ((words.drop 5).take 2 = ["מרב", "חסדא"]) else
  false

theorem textualCase (y : Nat) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 28).take 7 = ["דבת", "גירעון", "אין", "דלאו", "בת", "גירעון", "לא"]) ∧
    (y < 2 → deductible y = false) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp only [deductible, decide_eq_false_iff_not]
  omega

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 44).take 4 = ["והאי", "נמי", "בת", "גאולה"]) ∧
    (deductible 1 = false ∧ goesToPriests 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FieldConsecratedJustBeforeTheJubilee
