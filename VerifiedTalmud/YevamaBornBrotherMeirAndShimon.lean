import VerifiedTalmud.Catalog
/-! 19b:3–4. The first flag is Rabbi Meir’s view, the second a brother born before the levirate marriage. Rabbi Meir makes no difference whether he married first or the brother was born first. He disagrees only when the levirate marriage came first and the brother was born after; when the brother was born first he agrees. -/
namespace Talmud.YevamaBornBrotherMeirAndShimon
open Catalog

def paragraph3 : List String := ["הא", "בבא", "דסיפא", "למאן", "קתני", "לה", "אילימא", "לר'", "מאיר", "קתני", "לה", "מכדי", "לא", "שני", "ליה", "לרבי", "מאיר", "בין", "ייבם", "ואח\"כ", "נולד", "בין", "נולד", "ואח\"כ", "ייבם", "לערבינהו", "ולתנינהו"]
def paragraph4 : List String := ["אלא", "לאו", "רבי", "שמעון", "ובייבם", "ואח\"כ", "נולד", "פליג", "בנולד", "ואחר", "כך", "ייבם", "לא", "פליג", "ש\"מ"]

def words : List String := paragraph3 ++ paragraph4
abbrev exemptFromLevirate (meirView bornBeforeMarriage : Bool) : Bool := meirView || bornBeforeMarriage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 3 = ["ליה", "לרבי", "מאיר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 28).take 3 = ["לאו", "רבי", "שמעון"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 5 = ["לא", "שני", "ליה", "לרבי", "מאיר"]) ∧
    (exemptFromLevirate true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 35).take 6 = ["בנולד", "ואחר", "כך", "ייבם", "לא", "פליג"]) ∧
    (exemptFromLevirate false true = true ∧ exemptFromLevirate false false = false ∧ exemptFromLevirate m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.YevamaBornBrotherMeirAndShimon
