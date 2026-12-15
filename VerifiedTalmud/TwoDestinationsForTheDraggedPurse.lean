import VerifiedTalmud.Catalog
/-! 31b:5. In this stage of the argument the first coordinate is Shabbat transfer and the second acquisition by pulling for theft. Neither ordinary destination produces both violations. The private destination reverses the public result, motivating a third case. -/
namespace Talmud.TwoDestinationsForTheDraggedPurse
open Catalog

def words : List String := ["ודאפקיה", "להיכא", "אי", "דאפקיה", "לרה\"ר", "איסור", "שבת", "איכא", "איסור", "גניבה", "ליכא", "אי", "דאפקיה", "לרשות", "היחיד", "איסור", "גניבה", "איכא", "איסור", "שבת", "ליכא", "לא", "צריכא", "דאפקיה", "לצידי", "רשות", "הרבים"]

abbrev offenses (isPublic : Bool) := (isPublic,!isPublic)

theorem textualCase  :
    ((words.drop 5).take 6 = ["איסור", "שבת", "איכא", "איסור", "גניבה", "ליכא"]) ∧
    (offenses true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 13).take 8 = ["לרשות", "היחיד", "איסור", "גניבה", "איכא", "איסור", "שבת", "ליכא"] ∧
     (words.drop 24).take 3 = ["לצידי", "רשות", "הרבים"]) ∧
    (offenses false = (false,true) ∧ offenses p ≠ (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoDestinationsForTheDraggedPurse
