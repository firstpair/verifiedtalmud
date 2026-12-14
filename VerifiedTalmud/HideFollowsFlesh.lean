import VerifiedTalmud.Catalog
/-! 104a:2. The first flag marks a hide still with the flesh, the second a disqualification that arose. Timing relative to sprinkling is not modeled because Rabbi treats both times alike. Only the combination of attachment and a disqualification removes acceptance in this model. -/
namespace Talmud.HideFollowsFlesh
open Catalog

def words : List String := ["מאי", "רבי", "ומאי", "רבי", "אלעזר", "בר'", "שמעון", "דתניא", "רבי", "אומר", "הדם", "מרצה", "על", "העור", "בפני", "עצמו", "וכשהוא", "עם", "הבשר", "נולד", "בו", "פסול", "בין", "קודם", "זריקה", "בין", "לאחר", "זריקה", "הרי", "הוא", "כיוצא", "בו"]

abbrev hideAccepted (withFlesh disqualified : Bool) := !(withFlesh && disqualified)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 3 = ["דתניא", "רבי", "אומר"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 4).take 3 = ["אלעזר", "בר'", "שמעון"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 10).take 6 = ["הדם", "מרצה", "על", "העור", "בפני", "עצמו"]) ∧
    (hideAccepted false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w d : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 16).take 6 = ["וכשהוא", "עם", "הבשר", "נולד", "בו", "פסול"] ∧
     (words.drop 28).take 4 = ["הרי", "הוא", "כיוצא", "בו"]) ∧
    (hideAccepted w d = false ↔ w = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

end Talmud.HideFollowsFlesh
