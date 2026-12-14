import VerifiedTalmud.Catalog
/-! 59a:6–8. Use distinct integral ranks for the stated sequence. The last act must rank at least three steps after the first. For four consecutive ranks the proposed reversal of incense and lamps cannot fit the chain. -/
namespace Talmud.AaronEveningOrder
open Catalog

def paragraph6 : List String := ["ותניא", "כי", "קושיין", "תמיד", "קודם", "לקטרת", "קטרת", "קודמת", "לנרות", "ונרות", "קודמות", "לפסח", "יאוחר", "דבר", "שנאמר", "בו", "בערב", "ובין", "הערבים", "לדבר", "שלא", "נאמר", "בו", "אלא", "בין", "הערבים", "בלבד"]
def paragraph7 : List String := ["והא", "כתיב", "אותו", "האי", "אותו", "מיבעי", "ליה", "למעוטי", "עבודה", "שבפנים", "ומאי", "ניהו", "קטרת", "סלקא", "דעתך", "אמינא", "הואיל", "וכתיב", "(שמות", "ל,", "ח)", "ובהעלות", "אהרן", "את", "הנרות", "בין", "הערבים", "יקטירנה", "אימא", "נדליק", "נרות", "ברישא", "והדר", "נקטיר", "קטורת", "מיעט", "רחמנא", "אותו"]
def paragraph8 : List String := ["אלא", "בין", "הערבים", "יקטירנה", "למה", "לי", "הכי", "קאמר", "רחמנא", "בעידן", "דמדלקת", "נרות", "תהא", "מקטרא", "קטרת"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
def orderFits (daily incense lamps passover : Nat) := daily < incense ∧ incense < lamps ∧ lamps < passover

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 49).take 1 = ["אהרן"]) else
  false

theorem textualCase (d i l p : Nat) :
    (inPassage «aaron» = true ∧
     (words.drop 3).take 9 = ["תמיד", "קודם", "לקטרת", "קטרת", "קודמת", "לנרות", "ונרות", "קודמות", "לפסח"] ∧
     (words.drop 48).take 4 = ["ובהעלות", "אהרן", "את", "הנרות"]) ∧
    (orderFits d i l p → d+3 ≤ p) := by
  refine ⟨by decide, ?_⟩
  unfold orderFits
  omega

theorem consequence (d i l : Nat) :
    (inPassage «aaron» = true ∧
     (words.drop 55).take 7 = ["אימא", "נדליק", "נרות", "ברישא", "והדר", "נקטיר", "קטורת"] ∧
     (words.drop 74).take 6 = ["בעידן", "דמדלקת", "נרות", "תהא", "מקטרא", "קטרת"]) ∧
    (orderFits d i l (d+3) ↔ i = d+1 ∧ l = d+2) := by
  refine ⟨by decide, ?_⟩
  unfold orderFits
  omega

end Talmud.AaronEveningOrder
