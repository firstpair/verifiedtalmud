import VerifiedTalmud.Catalog
/-! 40a:17. The first flag marks such dates, the second selects the view he was asked about, that of the Rabbi Shimon who appears here only as an abbreviation. On that view nothing is set aside. The first flag records that Rabbi was just said to accept the rule of set-aside objects; the second that he answers his son by the rule that there is none. -/
namespace Talmud.UnripeDatesInTheBasket
open Catalog

def words : List String := ["ומי", "אית", "ליה", "לרבי", "מוקצה", "והא", "בעא", "מיניה", "ר'", "שמעון", "בר", "רבי", "מרבי", "פצעילי", "תמרה", "לר\"ש", "מהו", "א\"ל", "אין", "מוקצה", "לר\"ש"]

abbrev setAside (unripeDates shimonView : Bool) := unripeDates && !shimonView
abbrev difficulty (ruledSetAsideAbove answersBySimonsRule : Bool) := ruledSetAsideAbove && answersBySimonsRule

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 5 = ["ומי", "אית", "ליה", "לרבי", "מוקצה"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 9).take 3 = ["שמעון", "בר", "רבי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 18).take 2 = ["אין", "מוקצה"]) ∧
    (setAside u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 0).take 5 = ["ומי", "אית", "ליה", "לרבי", "מוקצה"]) ∧
    (difficulty a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.UnripeDatesInTheBasket
