import VerifiedTalmud.Catalog
/-! 49b:18. The flags say ben Azzai died and ben Zoma died; each death ended one class, the diligent and the expounders, so both deaths together end two. The first flag says Rabban Shimon ben Gamliel died, when troubles grew; the second that Rabbi died, when they doubled. Rabban Shimon ben Gamliel (abbreviated רשב״ג) is left unnamed because the list does not settle which one is meant. -/
namespace Talmud.WhenTheSagesDiedTroublesDoubled
open Catalog

def words : List String := ["משמת", "בן", "עזאי", "בטלו", "השקדנין", "משמת", "בן", "זומא", "בטלו", "הדרשנין", "משמת", "רשב\"ג", "עלה", "גובאי", "ורבו", "צרות", "משמת", "רבי", "הוכפלו", "צרות"]

abbrev ceasedCount (azzaiDied zomaDied : Bool) : Nat := (if azzaiDied then 1 else 0) + (if zomaDied then 1 else 0)
abbrev troubles (gamlielDied rabbiDied : Bool) : Nat := (if gamlielDied then 1 else 0) * (if rabbiDied then 2 else 1)

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 1).take 2 = ["בן", "עזאי"]) else
  if p = «shimon-b-zoma» then decide ((words.drop 6).take 2 = ["בן", "זומא"]) else
  if p = «rabi» then decide ((words.drop 16).take 2 = ["משמת", "רבי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 10 = ["משמת", "בן", "עזאי", "בטלו", "השקדנין", "משמת", "בן", "זומא", "בטלו", "הדרשנין"]) ∧
    (ceasedCount true true = 2 ∧ ceasedCount a false ≤ 1) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 16).take 4 = ["משמת", "רבי", "הוכפלו", "צרות"]) ∧
    (troubles true true = 2 * troubles true false ∧ troubles false r = 0) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WhenTheSagesDiedTroublesDoubled
