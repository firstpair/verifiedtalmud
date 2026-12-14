import VerifiedTalmud.Catalog
/-! 29a:1. The first flag marks a dedication for priests, the second consecrated property. Dedications for priests have no redemption. While in the owner’s house they are like consecrated property; once given to the priest they are like non-sacred property. The flags mark a dedication for priests and its delivery to the priest. -/
namespace Talmud.PriestsDedicationsInTheOwnersHouse
open Catalog

def words : List String := ["גמ׳", "תנו", "רבנן", "חרמי", "כהנים", "אין", "להן", "פדיון", "ונותנין", "לכהן", "חרמים", "כל", "זמן", "שהן", "בבית", "בעלים", "הרי", "הן", "כהקדש", "לכל", "דבריהן", "שנאמר", "(ויקרא", "כז,", "כח)", "כל", "חרם", "בישראל", "קדש", "קדשים", "הוא", "לה'", "נתנן", "לכהן", "הרי", "הן", "לכל", "דבריהן", "כחולין", "שנאמר", "(במדבר", "יח,", "יד)", "כל", "חרם", "בישראל", "לך", "יהיה:"]

abbrev redeemable (priestsCherem consecrated : Bool) := consecrated && !priestsCherem
abbrev treatedAsConsecrated (priestsCherem givenToPriest : Bool) := priestsCherem && !givenToPriest

theorem textualCase (c : Bool) :
    ((words.drop 3).take 5 = ["חרמי", "כהנים", "אין", "להן", "פדיון"]) ∧
    (redeemable true c = false ∧ redeemable false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (g : Bool) :
    ((words.drop 32).take 7 = ["נתנן", "לכהן", "הרי", "הן", "לכל", "דבריהן", "כחולין"]) ∧
    (treatedAsConsecrated true g = !g ∧ treatedAsConsecrated false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.PriestsDedicationsInTheOwnersHouse
