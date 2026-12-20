import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 101a:12, 101a:13. Compare Shmuel’s permission with the general refusal for pure items attributed next to Rav Kahana, whose identity is left open. If sufficient scarcity separately blocks release for ordinary use, both policies agree on that case. In analogy with wormy wood, count each animal with a disqualifying blemish once, including films on the eye. Given a positive threshold, calculate exactly when the remaining candidates fall short. No frequency is inferred from the text. -/
namespace Talmud.ScarcityOfAcceptableAnimals
open Catalog

def paragraph12 : List String := ["ולא", "היא", "שמיעא", "ליה", "ולא", "הדר", "ביה", "לאו", "אמרת", "התם", "כיון", "דלא", "שכיחי", "לא", "מיפרקי"]
def paragraph13 : List String := ["הכא", "נמי", "כיון", "דשכיחי", "מומין", "דפסלי", "בבהמה", "דאפילו", "בדוקין", "שבעין", "נמי", "פסלי", "הילכך", "לא", "שכיחי"]
def context101ap11 : List String := ["אמר", "רב", "פפא", "אי", "שמיעא", "ליה", "לשמואל", "הא", "דתניא", "המתפיס", "תמימים", "לבדק", "הבית", "אין", "פודין", "אותן", "אלא", "למזבח", "שכל", "הראוי", "למזבח", "אינו", "יוצא", "מידי", "מזבח", "לעולם", "ואף", "על", "גב", "דקדושת", "דמים", "נינהו", "אין", "נפדין", "הואיל", "וטהורים", "הם", "הוה", "הדר", "ביה"]
def context101ap10 : List String := ["בשלמא", "לבונה", "וכלי", "שרת", "לא", "שכיחי", "אלא", "עצים", "מישכח", "שכיחי", "עצים", "נמי", "כיון", "דאמר", "מר", "כל", "עץ", "שנמצא", "בו", "תולעת", "פסול", "לגבי", "מזבח", "הילכך", "לא", "שכיחי"]
def context101ap14 : List String := ["רב", "כהנא", "אמר", "טמאין", "נפדין", "טהורין", "אין", "נפדין", "וכן", "אמר", "ר'", "אושעיא", "טמאין", "נפדין", "טהורין", "אין", "נפדין", "איכא", "דאמרי", "אמר", "ר'", "אושעיא", "אפילו", "טהורין", "נפדין"]
def words : List String := paragraph12 ++ paragraph13

def redeemPure (generalPermission scarce : Bool) := generalPermission && !scarce
def available (stock defective : Nat) := stock - defective

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context101ap11.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «shmuel-(amora)» then decide ((context101ap11.drop 6).take 1 = ["לשמואל"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context101ap14.drop 0).take 8 = ["רב", "כהנא", "אמר", "טמאין", "נפדין", "טהורין", "אין", "נפדין"]) else
  false

theorem retraction (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 2).take 5 = ["שמיעא", "ליה", "ולא", "הדר", "ביה"] ∧
     (words.drop 10).take 5 = ["כיון", "דלא", "שכיחי", "לא", "מיפרקי"]) ∧
    (redeemPure true s = redeemPure false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem supply (threshold total bad : Nat) :
    ((context101ap10.drop 15).take 8 = ["כל", "עץ", "שנמצא", "בו", "תולעת", "פסול", "לגבי", "מזבח"] ∧
     (words.drop 17).take 5 = ["כיון", "דשכיחי", "מומין", "דפסלי", "בבהמה"] ∧
     (words.drop 22).take 5 = ["דאפילו", "בדוקין", "שבעין", "נמי", "פסלי"]) ∧
    (0 < threshold → (available total bad < threshold ↔ total < bad + threshold)) := by
  refine ⟨by decide, ?_⟩
  unfold available
  omega

end Talmud.ScarcityOfAcceptableAnimals
