import VerifiedTalmud.Catalog
/-! 24a:10–11. Three groups of witnesses on one day: if the days serve to designate the ox it is forewarned, if they serve the owner it is not. The flags mark three groups and the ox reading. An ox becomes forewarned only by testimony before the court and before the owner; either alone is not enough. -/
namespace Talmud.ThreeDaysForTheOxOrTheWitnesses
open Catalog

def paragraph10 : List String := ["למאי", "נפקא", "מינה", "דאתו", "תלתא", "כיתי", "סהדי", "בחד", "יומא", "אי", "אמרת", "לייעודי", "תורא", "מייעד", "ואי", "אמרת", "לייעודי", "גברא", "לא", "מייעד", "מימר", "אמר", "השתא", "הוא", "דקמסהדו", "בי", "מאי"]
def paragraph11 : List String := ["תא", "שמע", "אין", "השור", "נעשה", "מועד", "עד", "שיעידו", "בו", "בפני", "בעלים", "ובפני", "בית", "דין", "העידו", "בו", "בפני", "בית", "דין", "ושלא", "בפני", "בעלים", "בפני", "בעלים", "ושלא", "בפני", "בית", "דין", "אינו", "נעשה", "מועד", "עד", "שיעידו", "בו", "בפני", "בית", "דין", "ובפני", "בעלים"]

def words : List String := paragraph10 ++ paragraph11
abbrev forewarnedOneDay (threeGroups forOx : Bool) : Bool := threeGroups && forOx
abbrev becomesMuad (beforeOwner beforeCourt : Bool) : Bool := beforeOwner && beforeCourt

theorem textualCase (t : Bool) :
    ((words.drop 3).take 6 = ["דאתו", "תלתא", "כיתי", "סהדי", "בחד", "יומא"]) ∧
    (forewarnedOneDay true true = true ∧ forewarnedOneDay t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (o c : Bool) :
    ((words.drop 55).take 11 = ["אינו", "נעשה", "מועד", "עד", "שיעידו", "בו", "בפני", "בית", "דין", "ובפני", "בעלים"]) ∧
    (becomesMuad true true = true ∧ becomesMuad o false = false ∧ becomesMuad false c = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

end Talmud.ThreeDaysForTheOxOrTheWitnesses
