import VerifiedTalmud.Catalog
/-! 78b:16–17. The first flag marks a part that needs slaughter to be used, the second that the thief kept it. Legs need slaughter and count as a remnant; horns and fleece do not. The first flag marks a remnant kept, the second that he slaughtered or sold the animal. Whatever counts as a remnant exempts him from the fourfold or fivefold payment; the two Tannaim differ only on what counts. -/
namespace Talmud.LegsKeptByTheThief
open Catalog

def paragraph16 : List String := ["ואידך", "תנא", "דבי", "ר'", "שמעון", "בן", "אלעזר", "סבר", "ידיו", "ורגליו", "דצריכי", "טביחה", "הוי", "שיור", "ולא", "משלם", "תשלומי", "ארבעה", "וחמשה", "קרניה", "וגיזותיה", "דלא", "צריכי", "טביחה", "לא", "הוי", "שיור"]
def paragraph17 : List String := ["קשיא", "דר'", "שמעון", "בן", "אלעזר", "אדר'", "שמעון", "בן", "אלעזר", "תרי", "תנאי", "ואליבא", "דר\"ש", "בן", "אלעזר"]

def words : List String := paragraph16 ++ paragraph17
abbrev isRemnant (needsSlaughter kept : Bool) := needsSlaughter && kept
abbrev paysFourOrFive (keptRemnant slaughteredOrSold : Bool) := slaughteredOrSold && !keptRemnant

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 3).take 5 = ["ר'", "שמעון", "בן", "אלעזר", "סבר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 8).take 6 = ["ידיו", "ורגליו", "דצריכי", "טביחה", "הוי", "שיור"]) ∧
    (isRemnant true true = true ∧ isRemnant false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 36).take 6 = ["תרי", "תנאי", "ואליבא", "דר\"ש", "בן", "אלעזר"]) ∧
    (paysFourOrFive true true = false ∧ paysFourOrFive false true = true ∧ paysFourOrFive r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LegsKeptByTheThief
