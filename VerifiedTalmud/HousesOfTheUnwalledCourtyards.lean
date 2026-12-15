import VerifiedTalmud.Catalog
/-! 33a:8. Like houses of walled cities, they are redeemed at once and for all twelve months after the sale. The first flag marks a field, the second a house of an unwalled courtyard. Both go out in the Jubilee, unlike a house of a walled city. -/
namespace Talmud.HousesOfTheUnwalledCourtyards
open Catalog

def words : List String := ["מתני׳", "בתי", "החצרים", "נותנין", "להם", "כח", "יפה", "שבבתי", "ערי", "חומה", "וכח", "יפה", "שבשדות", "ונגאלין", "מיד", "וכל", "שנים", "עשר", "חדש", "כבתים", "ויוצאין", "ביובל", "ובגרעון", "כסף", "כשדות:"]

abbrev redemptionMonths : Nat := 12
abbrev returnsAtJubilee (field courtyardHouse : Bool) : Bool := field || courtyardHouse

theorem textualCase (n : Nat) :
    ((words.drop 15).take 5 = ["וכל", "שנים", "עשר", "חדש", "כבתים"]) ∧
    (n = redemptionMonths → n = 12) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

theorem consequence (f : Bool) :
    ((words.drop 20).take 2 = ["ויוצאין", "ביובל"]) ∧
    (returnsAtJubilee f true = true ∧ returnsAtJubilee false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HousesOfTheUnwalledCourtyards
