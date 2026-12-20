import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28a:3–5, 28a:6. Read one forbidden animal among many other offerings as the corrected case. For every total of at least three a strict ordinary majority can coexist with the stated prohibition. The narrower analogy assumes benefit itself is forbidden. The mishna extends the obstacle beyond that. Rav Kahana and Rav Shimi bar Ashi also distinguish mixtures among ordinary and sacred animals. This comparison addresses the first proposed limitation only. -/
namespace Talmud.AProhibitedAnimalInTenThousand
open Catalog

def paragraph3 : List String := ["גמ׳", "אמר", "מר", "אוסרין", "בכל", "שהן", "דלא", "בטלי", "ברובא", "תנינא", "כל", "הקדשים", "שנתערבו", "בחטאות", "מתות", "או", "בשור", "הנסקל", "אפי'", "אחד", "ברבוא", "ימותו"]
def paragraph4 : List String := ["וקשיא", "לן", "מאי", "קאמר"]
def paragraph5 : List String := ["הכי", "קתני", "נתערבו", "בהן", "מחטאות", "מתות", "או", "שור", "הנסקל", "אפילו", "ברבוא", "ימותו"]
def paragraph6 : List String := ["איצטריך", "ס\"ד", "אמינא", "התם", "הוא", "דאיסורי", "הנאה", "אבל", "הכא", "דלאו", "איסורי", "הנאה", "אימא", "ליבטל", "ברובא", "קמ\"ל"]
def context28ap8 : List String := ["אמר", "רב", "כהנא", "אמריתה", "לשמעתא", "קמיה", "דרב", "שימי", "בר", "אשי", "אמר", "לי", "חדא", "בחולין", "וחדא", "בקדשים"]
def context28ap1 : List String := ["מתני׳", "כל", "האסורין", "לגבי", "מזבח", "אוסרין", "בכל", "שהן", "הרובע", "והנרבע", "והמוקצה", "והנעבד", "והאתנן", "ומחיר", "והכלאים", "והטרפה", "ויוצא", "דופן"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6

def blocks (bad : Nat) := decide (0 < bad)
def analogy (benefitForbidden : Bool) (bad : Nat) := benefitForbidden && blocks bad

def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((context28ap8.drop 0).take 3 = ["אמר", "רב", "כהנא"]) else
  if p = «rav-shimi-b-ashi» then decide ((context28ap8.drop 6).take 4 = ["דרב", "שימי", "בר", "אשי"]) else
  false

theorem whichIsMixedIn (total : Nat) :
    ((words.drop 6).take 3 = ["דלא", "בטלי", "ברובא"] ∧
     (words.drop 22).take 4 = ["וקשיא", "לן", "מאי", "קאמר"] ∧
     (words.drop 28).take 4 = ["נתערבו", "בהן", "מחטאות", "מתות"]) ∧
    (3 ≤ total → 1 < total-1 ∧ blocks 1 = true) := by
  refine ⟨by decide, ?_⟩
  simp [blocks] <;> omega

theorem twoDomains (n : Nat) (banned : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (context28ap1.drop 1).take 7 = ["כל", "האסורין", "לגבי", "מזבח", "אוסרין", "בכל", "שהן"] ∧
     (context28ap8.drop 12).take 4 = ["חדא", "בחולין", "וחדא", "בקדשים"] ∧
     (words.drop 45).take 8 = ["אבל", "הכא", "דלאו", "איסורי", "הנאה", "אימא", "ליבטל", "ברובא"]) ∧
    (analogy banned n ≠ blocks n ↔ banned = false ∧ 0 < n) := by
  refine ⟨by decide, ?_⟩
  cases banned <;> simp [analogy, blocks] <;> omega

end Talmud.AProhibitedAnimalInTenThousand
