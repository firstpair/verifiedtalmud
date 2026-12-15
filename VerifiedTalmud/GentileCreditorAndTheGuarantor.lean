import VerifiedTalmud.Catalog
/-! 174b:8. The flags mark that the creditor is a gentile and that the guarantor was given bundles of money. For a Jewish creditor the guarantor’s acceptance does not show he received bundles. The speakers are unnamed in the Hebrew (the English supplies Rav Ashi and Rav Mordekhai). Same flags. Since a gentile creditor goes straight to the guarantor, the guarantor would not have accepted unless he was given bundles. -/
namespace Talmud.GentileCreditorAndTheGuarantor
open Catalog

def words : List String := ["א\"ל", "אדרבה", "אפילו", "למ\"ד", "לא", "חיישינן", "לצררי", "הני", "מילי", "ישראל", "אבל", "עובדי", "כוכבים", "כיון", "דדינייהו", "בתר", "ערבא", "אזלי", "אי", "לאו", "דאתפסיה", "צררי", "מעיקרא", "לא", "הוה", "מקבל", "ליה:"]

abbrev guarantorAccepts (gentileCreditor gotBundles : Bool) : Bool := !gentileCreditor || gotBundles

theorem textualCase (b : Bool) :
    ((words.drop 7).take 6 = ["הני", "מילי", "ישראל", "אבל", "עובדי", "כוכבים"]) ∧
    (guarantorAccepts false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 18).take 9 = ["אי", "לאו", "דאתפסיה", "צררי", "מעיקרא", "לא", "הוה", "מקבל", "ליה:"]) ∧
    (guarantorAccepts true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GentileCreditorAndTheGuarantor
