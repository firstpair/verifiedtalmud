import VerifiedTalmud.Catalog
/-! 43b:11. Compare the schools with true denoting Beit Hillel. Encode hand assignment and blessing order independently. The item in the left hand is blessed second in each account. -/
namespace Talmud.WineOilAndTheRightHand
open Catalog

def words : List String := ["ת\"ר", "הביאו", "לפניהם", "שמן", "ויין", "ב\"ש", "אומרים", "אוחז", "השמן", "בימינו", "ואת", "היין", "בשמאלו", "מברך", "על", "השמן", "וחוזר", "ומברך", "על", "היין", "ב\"ה", "אומרים", "אוחז", "את", "היין", "בימינו", "ואת", "השמן", "בשמאלו", "מברך", "על", "היין", "וחוזר", "ומברך", "על", "השמן", "וטחו", "בראש", "השמש", "ואם", "שמש", "ת\"ח", "הוא", "טחו", "בכותל", "מפני", "שגנאי", "לתלמיד", "חכם", "לצאת", "לשוק", "כשהוא", "מבושם"]

abbrev inHand (hillel rightHand : Bool) := if hillel == rightHand then "יין" else "שמן"
abbrev firstBlessing (hillel : Bool) := if hillel then "יין" else "שמן"

theorem textualCase (h : Bool) :
    ((words.drop 7).take 9 = ["אוחז", "השמן", "בימינו", "ואת", "היין", "בשמאלו", "מברך", "על", "השמן"] ∧
     (words.drop 22).take 10 = ["אוחז", "את", "היין", "בימינו", "ואת", "השמן", "בשמאלו", "מברך", "על", "היין"]) ∧
    (inHand h true = firstBlessing h ∧ inHand h false ≠ firstBlessing h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 13).take 7 = ["מברך", "על", "השמן", "וחוזר", "ומברך", "על", "היין"] ∧
     (words.drop 29).take 7 = ["מברך", "על", "היין", "וחוזר", "ומברך", "על", "השמן"]) ∧
    (firstBlessing (!h) = inHand h false ∧ inHand (!h) false = firstBlessing h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WineOilAndTheRightHand
