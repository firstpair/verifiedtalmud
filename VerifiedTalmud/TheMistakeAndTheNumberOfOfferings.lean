import VerifiedTalmud.Catalog
import VerifiedTalmud.ThreeProofsForAbaye
/-! 62b:7, 62b:9, 62b:16. Reuse the impasse on 61b. Hold fixed a candidate motivated by love or fear in this reconstruction. The suggested extra branch is available to Abaye but blocked by Rava’s position. For a combined error compare the proposed zero with the alternatives in Rava’s question to Rav Naḥman. Neither branch of that dilemma supplies it. The continuation returns to Rabbi Ami’s three services in a single lapse. Compare counting each separately with one per such lapse, assuming separate groups have intervening awareness. -/
namespace Talmud.TheMistakeAndTheNumberOfOfferings
open Catalog

def paragraph7 : List String := ["שוגג", "בלא", "מתכוין", "בעבודת", "כוכבים", "היכי", "דמי", "אי", "דקסבר", "בית", "הכנסת", "הוא", "והשתחוה", "לו", "הרי", "לבו", "לשמים", "אלא", "דחזא", "אנדרטא", "וסגיד", "ליה", "אי", "קבליה", "עליה", "באלוה", "מזיד", "הוא", "ואי", "לא", "קבליה", "עליה", "לא", "כלום", "היא"]
def paragraph9 : List String := ["אלא", "באומר", "מותר", "מה", "שאין", "כן", "בשבת", "דפטור", "לגמרי"]
def paragraph16 : List String := ["גופא"]
def context62bp8 : List String := ["אלא", "מאהבה", "ומיראה", "הניחא", "לאביי", "דאמר", "חייב", "אלא", "לרבא", "דאמר", "פטור", "מאי", "איכא", "למימר"]
def context62bp10 : List String := ["עד", "כאן", "לא", "בעא", "מיניה", "רבא", "מרב", "נחמן", "העלם", "זה", "וזה", "אלא", "אי", "לחיובי", "חדא", "אי", "לחיובי", "תרתי", "פטור", "לגמרי", "ליכא", "למאן", "דאמר"]
def context63ap1 : List String := ["אמר", "ר'", "אמי", "זיבח", "וקיטר", "וניסך", "בהעלם", "אחד", "אינו", "חייב", "אלא", "אחת", "אמר", "אביי", "מ\"ט", "דר'", "אמי", "אמר", "קרא", "(שמות", "כ,", "ה)", "לא", "תעבדם", "הכתוב", "עשאן", "כולן", "עבודה", "אחת"]
def words : List String := paragraph7 ++ paragraph9 ++ paragraph16

open ThreeProofsForAbaye
def expanded (heaven accepts motive counts : Bool) :=
  if !heaven && !accepts && motive && counts then 1 else status heaven accepts

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context62bp8.drop 4).take 3 = ["לאביי", "דאמר", "חייב"]) else
  if p = «rava» then decide ((context62bp8.drop 8).take 3 = ["לרבא", "דאמר", "פטור"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context62bp10.drop 6).take 2 = ["מרב", "נחמן"]) else
  if p = «rabbi-ammi» then decide ((context63ap1.drop 2).take 2 = ["אמי", "זיבח"]) else
  false

theorem ordinaryAlternatives (h a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 5 = ["אי", "דקסבר", "בית", "הכנסת", "הוא"] ∧
     (words.drop 22).take 13 = ["אי", "קבליה", "עליה", "באלוה", "מזיד", "הוא", "ואי", "לא", "קבליה", "עליה", "לא", "כלום", "היא"]) ∧
    (expanded h a true true ≠ expanded h a true false ↔ h = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

theorem notZero (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context62bp10.drop 12).take 6 = ["אי", "לחיובי", "חדא", "אי", "לחיובי", "תרתי"] ∧
     (words.drop 35).take 9 = ["אלא", "באומר", "מותר", "מה", "שאין", "כן", "בשבת", "דפטור", "לגמרי"]) ∧
    ((n = 1 ∨ n = 2) → 0 < n ∧ n ≠ 0) := by
  refine ⟨by decide, ?_⟩
  omega

theorem oneLapse (n : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (context63ap1.drop 3).take 9 = ["זיבח", "וקיטר", "וניסך", "בהעלם", "אחד", "אינו", "חייב", "אלא", "אחת"] ∧
     (words.drop 44).take 1 = ["גופא"]) ∧
    (3*n - n = 2*n ∧ (3*n = n ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheMistakeAndTheNumberOfOfferings
