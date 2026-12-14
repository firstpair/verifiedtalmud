import VerifiedTalmud.Catalog
/-! 64b:7. A true flag marks a communal offering. The Mishna states the rule for the communal one, and the Gemara infers the opposite for an individual’s. The inference fits Rabbi Yoḥanan, who relies on the ruling Rabbi Abba reports from Rav. -/
namespace Talmud.IndividualSinOfferingDies
open Catalog

def words : List String := ["תנן", "שאין", "חטאת", "צבור", "מתה", "הא", "דיחיד", "כי", "האי", "גוונא", "מתה", "בשלמא", "לרבי", "יוחנן", "כדרבי", "אבא", "אמר", "רב", "דאמר", "רבי", "אבא", "אמר", "רב"]

abbrev leftToDie (communal : Bool) := !communal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 2 = ["לרבי", "יוחנן"]) else
  if p = «rabbi-abba» then decide ((words.drop 14).take 2 = ["כדרבי", "אבא"]) else
  if p = «rav» then decide ((words.drop 16).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 4 = ["שאין", "חטאת", "צבור", "מתה"]) ∧
    (leftToDie c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 6 = ["הא", "דיחיד", "כי", "האי", "גוונא", "מתה"]) ∧
    (leftToDie true = false ∧ leftToDie false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IndividualSinOfferingDies
