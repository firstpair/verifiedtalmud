import VerifiedTalmud.Catalog
/-! 98a:9. The next line supplies two distinct answers, remembering the return and fearing the empire. Rav Ḥisda and Rav Yitzḥak bar Avdimi give one each. The formulation on 98a:10 leaves the assignment open. Swapping the allocation reverses either sage’s answer and preserves the pair. -/
namespace Talmud.ShushanOnTheEasternGate
open Catalog

def words : List String := ["תנן", "התם", "שער", "המזרח", "עליו", "שושן", "הבירה", "צורה", "מאי", "טעמא"]

def context98ap10 : List String := ["רב", "חסדא", "ורב", "יצחק", "בר", "אבדימי", "חד", "אמר", "כדי", "שידעו", "מהיכן", "באו", "וחד", "אמר", "כדי", "שתהא", "אימת", "מלכות", "עליהן"]
inductive Account where
  | return | imperialAwe
  deriving DecidableEq
def assigns (swapped first : Bool) : Account :=
  if swapped == first then .imperialAwe else .return
def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context98ap10.drop 0).take 2 = ["רב", "חסדא"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((context98ap10.drop 2).take 4 = ["ורב", "יצחק", "בר", "אבדימי"]) else
  false

theorem textualCase (other : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 2).take 6 = ["שער", "המזרח", "עליו", "שושן", "הבירה", "צורה"]) ∧
    (((context98ap10.drop 6).take 13 = ["חד", "אמר", "כדי", "שידעו", "מהיכן", "באו", "וחד", "אמר", "כדי", "שתהא", "אימת", "מלכות", "עליהן"]) ∧ (assigns other true ≠ assigns other false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases other <;> decide

theorem consequence (other first : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 8).take 2 = ["מאי", "טעמא"]) ∧
    (((context98ap10.drop 6).take 13 = ["חד", "אמר", "כדי", "שידעו", "מהיכן", "באו", "וחד", "אמר", "כדי", "שתהא", "אימת", "מלכות", "עליהן"]) ∧ ((assigns other first = .return ↔ assigns (!other) first = .imperialAwe) ∧ assigns other first = assigns (!other) (!first))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases other <;> cases first <;> decide

end Talmud.ShushanOnTheEasternGate
