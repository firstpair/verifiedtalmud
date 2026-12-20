import VerifiedTalmud.Catalog
/-! 172a:10. For two equal heirs and even revenue from the inherited rental facility, dividing in half exhausts the revenue irrespective of personal use. Keep the original private use of the bathhouse or press. Having servants or olives determines actual use in these examples, with neither brother excluded. -/
namespace Talmud.UnequalUseOfInheritedFacilities
open Catalog

def words : List String := ["מתני׳", "שני", "אחין", "אחד", "עני", "ואחד", "עשיר", "והניח", "להן", "אביהן", "מרחץ", "ובית", "הבד", "עשאן", "לשכר", "השכר", "לאמצע", "עשאן", "לעצמו", "הרי", "העשיר", "אומר", "לעני", "קח", "לך", "עבדים", "וירחצו", "במרחץ", "קח", "לך", "זיתים", "ובא", "ועשה", "בבית", "הבד"]


def rentShare (revenue : Nat) := revenue / 2
def privateUse (eligible equipped : Bool) := eligible && equipped

theorem lease (n : Nat) :
    ((words.drop 13).take 4 = ["עשאן", "לשכר", "השכר", "לאמצע"]) ∧
    (rentShare (2*n) = n ∧ 2*rentShare (2*n) = 2*n) := by
  refine ⟨by decide, ?_⟩
  unfold rentShare
  omega

theorem equipment (poor rich : Bool) :
    ((words.drop 17).take 2 = ["עשאן", "לעצמו"] ∧
     (words.drop 28).take 7 = ["קח", "לך", "זיתים", "ובא", "ועשה", "בבית", "הבד"]) ∧
    ((privateUse true poor ≠ privateUse true rich ↔ poor ≠ rich)) := by
  refine ⟨by decide, ?_⟩
  cases poor <;> cases rich <;> decide

end Talmud.UnequalUseOfInheritedFacilities
