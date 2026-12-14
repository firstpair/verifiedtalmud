import VerifiedTalmud.Catalog
/-! 57a:2. The first flag marks that the other priests feed teruma to a wife who is a convert’s daughter, the second that the same is settled for the priest with crushed testicles. Only both would make the cases alike. Rabbi Yoḥanan raised the question before Rabbi Oshaya, who did not resolve it, so the point is not established and the comparison fails. -/
namespace Talmud.DaughterOfConvertsLeftUnresolved
open Catalog

def words : List String := ["וכי", "תימא", "הכא", "נמי", "יש", "לו", "להאכיל", "בבת", "גרים", "והא", "מיבעיא", "בעי", "לה", "רבי", "יוחנן", "מרבי", "אושעיא", "ולא", "פשיט", "ליה"]

abbrev established (asked resolved : Bool) : Bool := !asked || resolved
abbrev comparable (otherPriestFeeds crushedFeedsSettled : Bool) : Bool := otherPriestFeeds && crushedFeedsSettled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 4 = ["בעי", "לה", "רבי", "יוחנן"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 15).take 2 = ["מרבי", "אושעיא"]) else
  false

theorem textualCase (o c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 0).take 9 = ["וכי", "תימא", "הכא", "נמי", "יש", "לו", "להאכיל", "בבת", "גרים"]) ∧
    (comparable o c = true ↔ (o = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 9).take 11 = ["והא", "מיבעיא", "בעי", "לה", "רבי", "יוחנן", "מרבי", "אושעיא", "ולא", "פשיט", "ליה"]) ∧
    (established true false = false ∧ comparable true (established true false) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DaughterOfConvertsLeftUnresolved
