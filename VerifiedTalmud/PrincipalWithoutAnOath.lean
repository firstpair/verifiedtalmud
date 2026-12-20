import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 41b:4. Rabbi Elazar’s objection uses the unpaid keeper’s potential double liability for a proven false theft oath. Compare that exceptional exposure with the paid keeper’s ordinary principal, for positive assets and the specified cases. The competing comparison values a charge independent of swearing. Use the minimum over the oath and no-oath branches as a precise measure of that criterion in these two scenarios. -/
namespace Talmud.PrincipalWithoutAnOath
open Catalog

def words : List String := ["ומאן", "דלא", "פריך", "סבר", "קרנא", "בלא", "שבועה", "עדיפא", "מכפילא", "בשבועה"]
def context41bp3 : List String := ["ואני", "אומר", "אינה", "משונה", "כר'", "אלעזר", "דאמר", "דא", "ודא", "אחת", "היא", "מאי", "דא", "ודא", "אחת", "משום", "דאיכא", "למפרך", "מה", "לשומר", "חנם", "שכן", "משלם", "תשלומי", "כפל", "בטוען", "טענת", "גנב"]
def context41bp2 : List String := ["ומאי", "משונה", "לא", "תאמר", "שליחות", "יד", "בשומר", "שכר", "ותיתי", "משומר", "חנם", "ומה", "שומר", "חנם", "שפטור", "בגנבה", "ואבדה", "שלח", "בה", "יד", "חייב", "שומר", "שכר", "שחייב", "בגנבה", "ואבידה", "לא", "כל", "שכן", "למאי", "הלכתא", "כתבינהו", "רחמנא", "לומר", "לך", "שליחות", "יד", "אינה", "צריכה", "חסרון"]


def exposure (paid swears : Bool) (principal : Nat) :=
  if paid then principal else if swears then 2 * principal else 0
def minimumExposure (paid : Bool) (principal : Nat) :=
  min (exposure paid true principal) (exposure paid false principal)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-unspecified-bavli» then decide ((context41bp3.drop 4).take 2 = ["כר'", "אלעזר"]) else
  false

theorem comparison (p : Nat) :
    (inPassage «rabbi-elazar-unspecified-bavli» = true ∧
     (context41bp3.drop 21).take 7 = ["שכן", "משלם", "תשלומי", "כפל", "בטוען", "טענת", "גנב"] ∧
     (words.drop 4).take 6 = ["קרנא", "בלא", "שבועה", "עדיפא", "מכפילא", "בשבועה"]) ∧
    (0 < p → exposure true false p < exposure false true p ∧ exposure false false p < exposure true false p) := by
  refine ⟨by decide, ?_⟩
  simp [exposure] <;> omega

theorem priority (p : Nat) :
    ((context41bp2.drop 6).take 5 = ["בשומר", "שכר", "ותיתי", "משומר", "חנם"] ∧
     (words.drop 0).take 10 = ["ומאן", "דלא", "פריך", "סבר", "קרנא", "בלא", "שבועה", "עדיפא", "מכפילא", "בשבועה"]) ∧
    (minimumExposure false p = 0 ∧ minimumExposure true p = p ∧ (minimumExposure false p < minimumExposure true p ↔ 0 < p)) := by
  refine ⟨by decide, ?_⟩
  simp [minimumExposure, exposure]

end Talmud.PrincipalWithoutAnOath
