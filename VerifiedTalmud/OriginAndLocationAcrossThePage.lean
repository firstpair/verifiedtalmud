import VerifiedTalmud.Catalog
/-! Read the two occurrences of in every place together. Keep the origin of the material and the presence of the stated admixture fixed. The question concerns the ritual classification in this baraita. Use the first origin enumerated at Niddah 34a:14 as the positive flag. In the second case only the presence of mixed urine changes the result under the stated rule. -/
namespace Talmud.OriginAndLocationAcrossThePage
open Catalog

def earlier : List String := ["ת\"ש", "נמצאת", "אומר", "שכבת", "זרע", "של", "ישראל", "טמאה", "בכל", "מקום"]
def later : List String := ["ואפי'", "במעי", "עובדת", "כוכבים", "ושל", "עובד", "כוכבים", "טהור'", "בכל", "מקום", "ואפי'", "במעי", "ישראלית", "חוץ", "ממי", "רגלים", "שבה"]

abbrev status1892 (firstOrigin _location admixture : Bool) := firstOrigin || admixture

theorem textualCase (o m : Bool) :
    (earlier.drop 7 = ["טמאה","בכל","מקום"] ∧ (later.drop 8).take 2 = ["בכל","מקום"]) ∧
    (status1892 o true m = status1892 o false m ∧ (status1892 true true m ≠ status1892 false false m ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases m <;> decide

theorem consequence (o l m : Bool) :
    (earlier.drop 5 = ["של","ישראל","טמאה","בכל","מקום"] ∧ later.drop 13 = ["חוץ","ממי","רגלים","שבה"]) ∧
    (status1892 o l m ≠ status1892 o l false ↔ o = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases l <;> cases m <;> decide

end Talmud.OriginAndLocationAcrossThePage
