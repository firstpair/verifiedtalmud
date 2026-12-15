import VerifiedTalmud.Catalog
/-! 52b:15–17. Isolate the special family honor rationale. The property at issue is the wife’s family burial ground. Assume the value of the wife’s grave does not exceed the total. Deduct it once. -/
namespace Talmud.ReturningTheInheritedBurialGround
open Catalog

def paragraph15 : List String := ["ר\"י", "בן", "ברוקה", "אומר", "אף", "היורש", "את", "אשתו", "יחזיר", "לבני", "וכו':", "מאי", "קסבר", "אי", "קסבר", "ירושת", "הבעל", "דאורייתא", "אמאי", "יחזיר", "לבני", "משפחה", "ואי", "קסבר", "ירושת", "הבעל", "דרבנן", "דמים", "מאי", "עבידתייהו"]
def paragraph16 : List String := ["לעולם", "קסבר", "ירושת", "הבעל", "דאוריית'", "והכא", "במאי", "עסקינן", "כגון", "שהורישתו", "אשתו", "בית", "הקברות", "ומשום", "פגם", "משפחה", "אמור", "רבנן", "לשקול", "דמי", "וליהדר"]
def paragraph17 : List String := ["וכדתניא", "המוכר", "קברו", "ודרך", "קברו", "מקום", "מעמדו", "ובית", "הספדו", "באים", "בני", "משפחה", "וקוברים", "אותו", "בעל", "כרחו", "משום", "פגם", "משפחה", "ומאי", "ינכה", "להם", "מן", "הדמים", "דמי", "קבר", "אשתו:"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev due (estate grave : Nat) := estate - grave
abbrev returnForHonor (cemetery honor : Bool) := cemetery && honor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 0).take 3 = ["ר\"י", "בן", "ברוקה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 15).take 7 = ["ירושת", "הבעל", "דאורייתא", "אמאי", "יחזיר", "לבני", "משפחה"] ∧
     (words.drop 38).take 8 = ["כגון", "שהורישתו", "אשתו", "בית", "הקברות", "ומשום", "פגם", "משפחה"]) ∧
    (returnForHonor c true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (v g : Nat) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 48).take 3 = ["לשקול", "דמי", "וליהדר"] ∧
     (words.drop 70).take 8 = ["ומאי", "ינכה", "להם", "מן", "הדמים", "דמי", "קבר", "אשתו:"]) ∧
    (g ≤ v → due v g + g = v ∧ due v g ≤ v) := by
  refine ⟨by decide, ?_⟩
  unfold due; omega

end Talmud.ReturningTheInheritedBurialGround
