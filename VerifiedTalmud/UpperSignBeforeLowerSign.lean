import VerifiedTalmud.Catalog
/-! 48a:11–12. The flags mark the lower sign, the upper sign, and Rabbi Meir’s view. With the lower sign she is an adult on every view and performs ḥalitza or levirate marriage. Rabbi Meir says she neither performs ḥalitza nor enters levirate marriage; the Rabbis treat her as an adult. -/
namespace Talmud.UpperSignBeforeLowerSign
open Catalog

def paragraph11 : List String := ["מתני׳", "בא", "סימן", "התחתון", "עד", "שלא", "בא", "העליון", "או", "חולצת", "או", "מתיבמת"]
def paragraph12 : List String := ["בא", "העליון", "עד", "שלא", "בא", "התחתון", "אף", "על", "פי", "שאי", "אפשר", "ר'", "מאיר", "אומר", "לא", "חולצת", "ולא", "מתיבמת"]

def words : List String := paragraph11 ++ paragraph12
abbrev adult (lowerSign upperSign meirView : Bool) : Bool := lowerSign || (upperSign && !meirView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 23).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase (u m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 7 = ["בא", "סימן", "התחתון", "עד", "שלא", "בא", "העליון"]) ∧
    (adult true u m = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 7 = ["ר'", "מאיר", "אומר", "לא", "חולצת", "ולא", "מתיבמת"]) ∧
    (adult false true true = false ∧ adult false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UpperSignBeforeLowerSign
