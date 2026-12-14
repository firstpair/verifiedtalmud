import VerifiedTalmud.Catalog
/-! 34b:2–3. Only an intent beyond its time or place, since such a presenting is accepted to make the offering piggul; the second flag marks that acceptance. Reish Lakish asks; on Rabbi Yoḥanan’s answer it does not, since there is no intent beyond time or place. -/
namespace Talmud.WhenInvalidPresentingLeavesARemainder
open Catalog

def paragraph2 : List String := ["וכולן", "שקיבלו", "כו':", "בעא", "מיניה", "ריש", "לקיש", "מרבי", "יוחנן", "פסול", "מהו", "שיעשה", "שירים"]
def paragraph3 : List String := ["אמר", "ליה", "אין", "עושה", "שירים", "אלא", "חוץ", "לזמנו", "וחוץ", "למקומו", "הואיל", "ומרצה", "לפיגולו"]

def words : List String := paragraph2 ++ paragraph3
abbrev makesRemainder (timeOrPlaceIntent acceptedForPiggul : Bool) := timeOrPlaceIntent && acceptedForPiggul

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 3 = ["ריש", "לקיש", "מרבי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["מרבי", "יוחנן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 8 = ["אין", "עושה", "שירים", "אלא", "חוץ", "לזמנו", "וחוץ", "למקומו"]) ∧
    (makesRemainder true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 4 = ["פסול", "מהו", "שיעשה", "שירים"]) ∧
    (makesRemainder false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WhenInvalidPresentingLeavesARemainder
