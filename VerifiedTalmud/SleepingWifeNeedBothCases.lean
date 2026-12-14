import VerifiedTalmud.Catalog
/-! 78a:19–20. A true flag marks a woman who is asleep when the bill is put in her hand. Each flag records that one of the two disputes was stated. The passage concludes that both are required. -/
namespace Talmud.SleepingWifeNeedBothCases
open Catalog

def paragraph19 : List String := ["וצריכא", "דאי", "איתמר", "בהך", "קמייתא", "בההיא", "קאמר", "רבי", "משום", "דבת", "איגרושי", "היא", "אבל", "נתן", "בידה", "והיא", "ישנה", "דלאו", "בת", "איגרושי", "היא", "אימא", "מודי", "ליה", "לרבי", "שמעון", "בן", "אלעזר"]
def paragraph20 : List String := ["ואי", "איתמר", "בהא", "בהא", "קאמר", "ר'", "שמעון", "בן", "אלעזר", "אבל", "בהך", "אימא", "מודי", "ליה", "לרבי", "צריכא"]

def words : List String := paragraph19 ++ paragraph20
abbrev divorceable (asleep : Bool) := !asleep
abbrev needed (firstStated secondStated : Bool) := firstStated && secondStated

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 6).take 2 = ["קאמר", "רבי"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 25).take 3 = ["שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 12).take 5 = ["אבל", "נתן", "בידה", "והיא", "ישנה"]) ∧
    (divorceable a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 39).take 5 = ["אימא", "מודי", "ליה", "לרבי", "צריכא"]) ∧
    (needed a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SleepingWifeNeedBothCases
