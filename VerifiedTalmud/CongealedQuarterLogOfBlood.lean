import VerifiedTalmud.Catalog
/-! 17a:7–8. One who overlay part of it is pure; one who overlay all of it is impure. The first flag is that he covered all of it; the second that a full quarter-log is there. A quarter-log of blood that one stirred is pure, so the stirring removes the impurity whatever the measure. Rabbi Ḥanina is taken to be Rabbi Ḥanina bar Ḥama, Rabbi's student. -/
namespace Talmud.CongealedQuarterLogOfBlood
open Catalog

def paragraph7 : List String := ["ומנא", "תימרא", "מדתניא", "נשפך", "על", "הרצפה", "והיה", "מקומה", "קטפרס", "איהל", "על", "מקצתו", "טהור", "איהל", "על", "כולו", "טמא"]
def paragraph8 : List String := ["מאי", "מקצתו", "אילימא", "מקצת", "דם", "והא", "אמר", "רבי", "חנינא", "אמר", "רבי", "רביעית", "דם", "שהגיס", "בה", "טהורה"]

def words : List String := paragraph7 ++ paragraph8
abbrev impureByTent (coversAll fullQuarter : Bool) : Bool := coversAll && fullQuarter
abbrev bloodImpure (quarter stirred : Bool) : Bool := quarter && !stirred

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 24).take 2 = ["רבי", "חנינא"]) else
  if p = «rabi» then decide ((words.drop 24).take 1 = ["רבי"]) else
  false

theorem textualCase (q : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 9).take 8 = ["איהל", "על", "מקצתו", "טהור", "איהל", "על", "כולו", "טמא"]) ∧
    (impureByTent false q = false ∧ impureByTent true true = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (q : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 28).take 5 = ["רביעית", "דם", "שהגיס", "בה", "טהורה"]) ∧
    (bloodImpure q true = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.CongealedQuarterLogOfBlood
