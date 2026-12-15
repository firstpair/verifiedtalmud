import VerifiedTalmud.Catalog
/-! 71b:9–11. Beit Shammai concede that she eats second tithe, separates halla, brings it near the dough, and names it; the model lists those four acts. The first flag marks Beit Shammai’s view (otherwise Beit Hillel’s), the second that she completed the days of purity. Beit Shammai require a final immersion; Beit Hillel do not. -/
namespace Talmud.BeitShammaiConcessionsOnPurityDays
open Catalog

def paragraph9 : List String := ["מתני׳", "ומודים", "שהיא", "אוכלת", "במעשר", "וקוצה", "לה", "חלה", "ומקפת", "וקורא", "לה", "שם"]
def paragraph10 : List String := ["ואם", "נפל", "מרוקה", "ומדם", "טהרה", "על", "ככר", "של", "תרומה", "שהוא", "טהור"]
def paragraph11 : List String := ["ב\"ש", "אומרים", "צריכה", "טבילה", "באחרונה", "ובית", "הלל", "אומרים", "אינה", "צריכה", "טבילה", "באחרונה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev concededActs : List String := ["eats second tithe", "separates halla", "brings it near the dough", "names it halla"]
abbrev needsFinalImmersion (shammai completedPurityDays : Bool) := shammai && completedPurityDays

theorem textualCase  :
    ((words.drop 1).take 11 = ["ומודים", "שהיא", "אוכלת", "במעשר", "וקוצה", "לה", "חלה", "ומקפת", "וקורא", "לה", "שם"]) ∧
    (concededActs.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 23).take 5 = ["ב\"ש", "אומרים", "צריכה", "טבילה", "באחרונה"]) ∧
    (needsFinalImmersion true true = true ∧ needsFinalImmersion false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BeitShammaiConcessionsOnPurityDays
