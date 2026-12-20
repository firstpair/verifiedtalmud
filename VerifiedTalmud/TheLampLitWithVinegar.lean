import VerifiedTalmud.Catalog
/-! 25a:5. Use the identification of the father in the aligned account, supported by the neighboring story. Compare an oil-only expectation with his reassurance conditional on the same command applying to vinegar. Represent the stated continuous burning as one interval from lighting. Reaching the endpoint implies every earlier observation lies inside it. No physical duration for either fuel is assumed. -/
namespace Talmud.TheLampLitWithVinegar
open Catalog

def words : List String := ["חד", "בי", "שמשי", "חזייה", "לברתיה", "דהוות", "עציבא", "אמר", "לה", "בתי", "למאי", "עציבת", "אמרה", "ליה", "כלי", "של", "חומץ", "נתחלף", "לי", "בכלי", "של", "שמן", "והדלקתי", "ממנו", "אור", "לשבת", "אמר", "לה", "בתי", "מאי", "איכפת", "לך", "מי", "שאמר", "לשמן", "וידלוק", "הוא", "יאמר", "לחומץ", "וידלוק", "תנא", "היה", "דולק", "והולך", "כל", "היום", "כולו", "עד", "שהביאו", "ממנו", "אור", "להבדלה"]
def context25ap6 : List String := ["ר'", "חנינא", "בן", "דוסא", "הוו", "ליה", "הנך", "עיזי", "אמרו", "ליה", "קא", "מפסדן", "אמר", "אי", "קא", "מפסדן", "ניכלינהו", "דובי", "ואי", "לא", "כל", "חדא", "וחדא", "תיתי", "לאורתא", "דובא", "בקרנייהו", "לאורתא", "אייתי", "כל", "חדא", "וחדא", "דובא", "בקרנייהו"]


def alight (kindled : Bool) (duration instant : Nat) :=
  kindled && decide (instant ≤ duration)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-dosa» then decide ((context25ap6.drop 0).take 4 = ["ר'", "חנינא", "בן", "דוסא"]) else
  false

theorem sourceOfLight (oil told : Bool) :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 14).take 8 = ["כלי", "של", "חומץ", "נתחלף", "לי", "בכלי", "של", "שמן"] ∧
     (words.drop 32).take 8 = ["מי", "שאמר", "לשמן", "וידלוק", "הוא", "יאמר", "לחומץ", "וידלוק"]) ∧
    ((oil || (!oil && told)) ≠ oil ↔ oil = false ∧ told = true) := by
  refine ⟨by decide, ?_⟩
  cases oil <;> cases told <;> decide

theorem untilSeparation (t h d : Nat) :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 41).take 11 = ["היה", "דולק", "והולך", "כל", "היום", "כולו", "עד", "שהביאו", "ממנו", "אור", "להבדלה"]) ∧
    (t ≤ h → alight true d h = true → alight true d t = true) := by
  refine ⟨by decide, ?_⟩
  simp [alight] <;> omega

end Talmud.TheLampLitWithVinegar
