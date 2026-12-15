import VerifiedTalmud.Catalog
/-! 12b:10–11. Sabbatical produce is for eating and not for burning; since this dough would be burned if impure, it should be exempt. The flags mark dough burned if impure and the verse “for your generations”. Ḥalla is different, since “for your generations” is written of it. -/
namespace Talmud.SabbaticalDoughAndForYourGenerations
open Catalog

def paragraph10 : List String := ["ואמאי", "כיון", "דאילו", "מטמיא", "בת", "שריפה", "היא", "לאכלה", "אמר", "רחמנא", "ולא", "לשריפה"]
def paragraph11 : List String := ["שאני", "הכא", "דכתיב", "לדורותיכם"]

def words : List String := paragraph10 ++ paragraph11
abbrev challaDue (burnIfImpure generations : Bool) : Bool := !burnIfImpure || generations

theorem textualCase  :
    ((words.drop 7).take 5 = ["לאכלה", "אמר", "רחמנא", "ולא", "לשריפה"]) ∧
    (challaDue true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 12).take 4 = ["שאני", "הכא", "דכתיב", "לדורותיכם"]) ∧
    (challaDue b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SabbaticalDoughAndForYourGenerations
