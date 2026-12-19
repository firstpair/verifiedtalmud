import VerifiedTalmud.Catalog
/-! 19b:13. Under Rava’s analogy to damages, use the difference in the same person’s valuations. A common upward shift of both appraisals cancels. For the arm alone assume no fixed statutory valuation. The market-value undertaking then exceeds that zero baseline exactly when removal reduces the appraisal. -/
namespace Talmud.AssessmentOfTheForearm
open Catalog

def words : List String := ["מתני׳", "דמי", "ידי", "עלי", "שמין", "אותו", "כמה", "הוא", "שוה", "ביד", "ובלא", "יד", "זה", "חומר", "בנדרים", "מבערכין:"]

def context19bp14 : List String := ["גמ׳", "היכי", "שיימינן", "ליה", "אמר", "רבא", "אומדין", "אותו", "אומד", "של", "נזקין"]
def value (whole withoutArm : Nat) := whole - withoutArm
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context19bp14.drop 4).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (a b k : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 11 = ["דמי", "ידי", "עלי", "שמין", "אותו", "כמה", "הוא", "שוה", "ביד", "ובלא", "יד"]) ∧
    (((context19bp14.drop 6).take 5 = ["אומדין", "אותו", "אומד", "של", "נזקין"]) ∧ (value (a + k) (b + k) = value a b ∧ (b ≤ a → b + value a b = a))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold value
  omega

theorem consequence (a b : Nat) :
    ((words.drop 12).take 4 = ["זה", "חומר", "בנדרים", "מבערכין:"]) ∧
    (0 < value a b ↔ b < a) := by
  refine ⟨by decide, ?_⟩
  unfold value
  omega

end Talmud.AssessmentOfTheForearm
