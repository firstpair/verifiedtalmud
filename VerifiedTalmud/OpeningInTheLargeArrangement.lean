import VerifiedTalmud.Catalog
/-! 30a:2–3. The flags mark the second of the two Sages, Rav Huna and Rav Ḥisda (which is which is not stated), and that the kindling is lit at the opening. One says the opening lets the wind blow in; the other that they lit the kindling there. The flags mark lighting between the logs and at the opening. He answers that they lit in several places, so both sites were used. -/
namespace Talmud.OpeningInTheLargeArrangement
open Catalog

def paragraph2 : List String := ["סידר", "את", "המערכה", "גדולה", "וכו':", "מאי", "טעמא", "רב", "הונא", "ורב", "חסדא", "חד", "אמר", "כדי", "שתהא", "הרוח", "מנשבת", "בה", "וחד", "אמר", "כדי", "שיהו", "מציתין", "את", "האליתא", "משם"]
def paragraph3 : List String := ["מיתיבי", "ריוח", "היה", "בהן", "בין", "הגזירין", "שהיו", "מציתין", "את", "האליתא", "משם", "אמר", "לך", "מקומות", "מקומות", "עבדי:"]

def words : List String := paragraph2 ++ paragraph3
abbrev ignitionView (secondSage litAtOpening : Bool) : Bool := secondSage && litAtOpening
abbrev ignitionSites (betweenLogs atOpening : Bool) : Nat := (if betweenLogs then 1 else 0) + (if atOpening then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 7).take 2 = ["רב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 9).take 2 = ["ורב", "חסדא"]) else
  false

theorem textualCase (s o : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 20).take 6 = ["כדי", "שיהו", "מציתין", "את", "האליתא", "משם"]) ∧
    (ignitionView s o = true ↔ s = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 39).take 3 = ["מקומות", "מקומות", "עבדי:"]) ∧
    (ignitionSites true o = 2 ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.OpeningInTheLargeArrangement
