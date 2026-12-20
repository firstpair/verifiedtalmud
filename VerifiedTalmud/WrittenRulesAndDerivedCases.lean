import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoVerbalAnalogiesForTheDaughter
/-! 11a:9–11, 11a:16. For an arbitrary requirement on collection, add it to carrying when the shared wording transfers it. This direction of inclusion adds a constraint exactly if collection has one that was missing on the carrying side. The following side identifies the unexpressed case and two verbal analogies. In the existing two-step model, a prohibition can be derived without the further penalty exactly when only the first analogy is available. -/
namespace Talmud.WrittenRulesAndDerivedCases
open Catalog

def paragraph9 : List String := ["עבודות:", "מיכתב", "כתיבן", "לא", "נצרכא", "אלא", "להולכת", "הדם", "דתניא", "(ויקרא", "א,", "ה)", "והקריבו", "זו", "קבלת", "הדם"]
def paragraph10 : List String := ["ואפקה", "רחמנא", "בלשון", "הולכה", "דכתיב", "(ויקרא", "א,", "יג)", "והקריב", "הכהן", "את", "הכל", "והקטיר", "המזבחה", "ואמר", "מר", "זו", "הולכת", "אברים", "לכבש"]
def paragraph11 : List String := ["למימרא", "דהולכה", "לא", "תפקה", "מכלל", "קבלה:"]
def paragraph16 : List String := ["עריות:", "מיכתב", "כתיבן", "לא", "נצרכא"]
def context11bp1 : List String := ["לבתו", "מאנוסתו", "דלא", "כתיבא"]
def context11bp2 : List String := ["דאמר", "רבא", "אמר", "לי", "ר'", "יצחק", "בר", "אבדימי", "אתיא", "הנה", "הנה"]
def context11bp3 : List String := ["אתיא", "זימה", "זימה:"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph16

def extendRule (receiving explicitCarry shared : Bool) := explicitCarry || (shared && receiving)

theorem carrying (receive carry : Bool) :
    ((words.drop 3).take 5 = ["לא", "נצרכא", "אלא", "להולכת", "הדם"] ∧
     (words.drop 18).take 2 = ["בלשון", "הולכה"] ∧
     (words.drop 37).take 5 = ["דהולכה", "לא", "תפקה", "מכלל", "קבלה:"]) ∧
    ((extendRule receive carry true ≠ extendRule receive carry false ↔ receive = true ∧ carry = false) ∧ (receive = true → extendRule receive carry true = true)) := by
  refine ⟨by decide, ?_⟩
  cases receive <;> cases carry <;> decide

theorem derivedCase (h z : Bool) :
    ((context11bp1.drop 0).take 4 = ["לבתו", "מאנוסתו", "דלא", "כתיבא"] ∧
     (context11bp2.drop 8).take 3 = ["אתיא", "הנה", "הנה"] ∧
     (context11bp3.drop 0).take 3 = ["אתיא", "זימה", "זימה:"] ∧
     (words.drop 42).take 5 = ["עריות:", "מיכתב", "כתיבן", "לא", "נצרכא"]) ∧
    (((TwoVerbalAnalogiesForTheDaughter.derivedRules h z).1 = true ∧ (TwoVerbalAnalogiesForTheDaughter.derivedRules h z).2 = false) ↔ h = true ∧ z = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases z <;> decide

end Talmud.WrittenRulesAndDerivedCases
