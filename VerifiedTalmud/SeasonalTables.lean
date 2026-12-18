import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SeasonalTables
open Catalog

/- SOURCE: Avodah Zarah 11a:6.
MODELING: Read the homily as constant presence at each named table. Count table-season observations, recording each listed item once per observation. No identification of a particular emperor beyond the passage. -/

def table (who : Person) (w r l c d : Nat) := (who=«antoninus1» ∨ who=rabi) ∧ w+r=l ∧ w+r=c ∧ w+r=d

def attribution6 : List String := ["(בראשית", "כה,", "כג)", "ויאמר", "ה'", "לה", "שני", "גוים", "בבטנך", "אמר", "רב", "יהודה", "אמר", "רב", "אל", "תקרי", "גוים", "אלא", "גיים", "זה", "אנטונינוס", "ורבי", "שלא", "פסקו", "מעל", "שולחנם", "לא", "חזרת", "ולא", "קישות", "ולא", "צנון", "לא", "בימות", "החמה", "ולא", "בימות", "הגשמים", "דאמר", "מר", "צנון", "מחתך", "אוכל", "חזרת", "מהפך", "מאכל", "קישות", "מרחיב", "מעיים"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution6.drop 10).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution6.drop 12).take 3 = ["אמר", "רב", "אל"]) else
  if p = «rabi» then decide ((attribution6.drop 21).take 1 = ["ורבי"]) else
  if p = «rebecca» then decide ((attribution6.drop 3).take 3 = ["ויאמר", "ה'", "לה"]) else
  if p = «jacob» then decide ((attribution6.drop 6).take 3 = ["שני", "גוים", "בבטנך"]) else
  if p = «esau» then decide ((attribution6.drop 7).take 2 = ["גוים", "בבטנך"]) else
  false

theorem combinedSightings (warm : Nat) (rain : Nat) (lettuce : Nat) (cucumber : Nat) (radish : Nat) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabi» = true ∧
     participant «rebecca» = true ∧
     participant «jacob» = true ∧
     participant «esau» = true) ∧
    (table «antoninus1» warm rain lettuce cucumber radish → lettuce+cucumber+radish=3*(warm+rain)) := by
  refine ⟨by decide, ?_⟩
  unfold table at *
  grind

theorem seasonReconstruction (warm : Nat) (rain : Nat) (lettuce : Nat) (cucumber : Nat) (radish : Nat) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabi» = true ∧
     participant «rebecca» = true ∧
     participant «jacob» = true ∧
     participant «esau» = true) ∧
    (table «antoninus1» warm rain lettuce cucumber radish → ∀ r l c d : Nat, table rabi warm r l c d → l+c+d=lettuce+cucumber+radish → r=rain) := by
  refine ⟨by decide, ?_⟩
  unfold table at *
  grind

end Talmud.SeasonalTables
