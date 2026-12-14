import VerifiedTalmud.Catalog
/-! 59b:10–12. Ground frankincense cannot be gathered but is not absorbed. The flag says the reason for validity is that frankincense can be gathered; under that reason the offering is disqualified, under the other it stays valid. The flags say whether the frankincense can be gathered and whether it stays unabsorbed. The mishna gives both reasons together. The two reasons agree exactly when the two properties coincide, so the ordinary case, where both hold, cannot decide the case of ground frankincense. -/
namespace Talmud.GroundFrankincenseOnTheSinOffering
open Catalog

def paragraph10 : List String := ["בעא", "רבה", "בר", "רב", "הונא", "מרבי", "יוחנן", "נתן", "עליה", "לבונה", "שחוקה", "מהו", "משום", "דאפשר", "ללקטה", "והא", "לא", "אפשר", "ללקטה", "או", "דילמא", "משום", "דלא", "מיבלעא", "והא", "נמי", "לא", "מיבלעא"]
def paragraph11 : List String := ["תא", "שמע", "ולבונה", "ילקטנה"]
def paragraph12 : List String := ["דלמא", "חדא", "ועוד", "קאמר", "חדא", "דלא", "מיבלעא", "ועוד", "ילקטנה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev validUnder (reasonIsGathering gatherable notAbsorbed : Bool) := if reasonIsGathering then gatherable else notAbsorbed

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 0).take 5 = ["בעא", "רבה", "בר", "רב", "הונא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["מרבי", "יוחנן", "נתן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 5 = ["נתן", "עליה", "לבונה", "שחוקה", "מהו"]) ∧
    (validUnder r false true = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (g a : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 5 = ["חדא", "דלא", "מיבלעא", "ועוד", "ילקטנה"]) ∧
    ((validUnder true g a = validUnder false g a) ↔ g = a) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases a <;> decide

end Talmud.GroundFrankincenseOnTheSinOffering
