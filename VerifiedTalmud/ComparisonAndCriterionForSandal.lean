import VerifiedTalmud.Catalog
/-! 25b:11. Preserve the order of the two comparisons without inferring that they exclude each other. Test the additional necessary condition in the testimony alone. Passing this test is not a complete classification. -/
namespace Talmud.ComparisonAndCriterionForSandal
open Catalog

def words : List String := ["המפלת", "סנדל", "וכו'", "ת\"ר", "סנדל", "דומה", "לדג", "של", "ים", "מתחלתו", "ולד", "הוא", "אלא", "שנרצף", "רשב\"ג", "אומר", "סנדל", "דומה", "ללשון", "של", "שור", "הגדול", "משום", "רבותינו", "העידו", "סנדל", "צריך", "צורת", "פנים"]

abbrev comparisons := [("baraita","fish"), ("Rabban Shimon ben Gamliel","tongue")]
abbrev passesFaceTest (resembles facialForm : Bool) := resembles && facialForm

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 14).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 4).take 5 = ["סנדל", "דומה", "לדג", "של", "ים"] ∧
     (words.drop 14).take 8 = ["רשב\"ג", "אומר", "סנדל", "דומה", "ללשון", "של", "שור", "הגדול"]) ∧
    (comparisons.map Prod.snd = ["fish","tongue"] ∧ (comparisons.map Prod.snd).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 22).take 7 = ["משום", "רבותינו", "העידו", "סנדל", "צריך", "צורת", "פנים"]) ∧
    (passesFaceTest r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ComparisonAndCriterionForSandal
