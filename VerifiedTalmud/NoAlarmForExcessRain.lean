import VerifiedTalmud.Catalog
/-! 22b:14. The flags mark a communal trouble and the case of excessive rain. Rabbi Yoḥanan’s reason treats it as an abundance of good. -/
namespace Talmud.NoAlarmForExcessRain
open Catalog

def words : List String := ["על", "כל", "צרה", "שלא", "תבא", "על", "הצבור", "כו':", "ת\"ר", "על", "כל", "צרה", "שלא", "תבא", "על", "הצבור", "מתריעין", "עליה", "חוץ", "מרוב", "גשמים", "מ\"ט", "אמר", "ר'", "יוחנן", "לפי", "שאין", "מתפללין", "על", "רוב", "הטובה"]

abbrev alarm (trouble excessRain : Bool) := trouble && !excessRain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 1 = ["יוחנן"]) else
  false

theorem textualCase (t r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 5 = ["מתריעין", "עליה", "חוץ", "מרוב", "גשמים"]) ∧
    (alarm t r = true ↔ t = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 6 = ["לפי", "שאין", "מתפללין", "על", "רוב", "הטובה"]) ∧
    (alarm t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.NoAlarmForExcessRain
