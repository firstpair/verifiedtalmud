import VerifiedTalmud.Catalog
/-! 3a:10. A true flag marks the citizen of the verse. Rabbi Shimon holds that the offering still requires libations. -/
namespace Talmud.LibationsWithTheOffering
open Catalog

def words : List String := ["ואין", "מביא", "(עליהן)", "נסכים", "אבל", "קרבנו", "טעון", "נסכים", "דברי", "רבי", "שמעון", "מנה\"מ", "דתנו", "רבנן", "(במדבר", "טו,", "יג)", "אזרח", "אזרח", "מביא", "נסכים", "ואין", "העובד", "כוכבים", "מביא", "נסכים", "יכול", "לא", "תהא", "עולתו", "טעונה", "נסכים", "ת\"ל", "ככה"]

abbrev bringsLibations (citizen : Bool) := citizen
abbrev offeringNeeds (_citizen : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 1 = ["שמעון"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 8 = ["אזרח", "מביא", "נסכים", "ואין", "העובד", "כוכבים", "מביא", "נסכים"]) ∧
    (bringsLibations c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 7 = ["אבל", "קרבנו", "טעון", "נסכים", "דברי", "רבי", "שמעון"]) ∧
    (bringsLibations c ≠ offeringNeeds c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LibationsWithTheOffering
