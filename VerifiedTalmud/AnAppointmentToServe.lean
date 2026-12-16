import VerifiedTalmud.Catalog
/-! 10b:1. The first person continues Rabban Gamliel’s speech at the end of 10a. The ordered pair records the servant and the beneficiary of service. The cited advice puts the people in the position of receiving service. The comparison reverses each role in the privilege model. -/
namespace Talmud.AnAppointmentToServe
open Catalog

def words : List String := ["עבדות", "אני", "נותן", "לכם", "שנאמר", "(מלכים", "א", "יב,", "ז)", "וידברו", "אליו", "לאמר", "אם", "היום", "תהיה", "עבד", "לעם", "הזה:"]

abbrev serves624 (officialServes : Bool) := if officialServes then ("official","people") else ("people","official")

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 1).take 3 = ["אני", "נותן", "לכם"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 4 = ["עבדות", "אני", "נותן", "לכם"]) ∧
    (serves624 true = ("official","people")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 12).take 6 = ["אם", "היום", "תהיה", "עבד", "לעם", "הזה:"]) ∧
    (serves624 true = (serves624 false).swap) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnAppointmentToServe
