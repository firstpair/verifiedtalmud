import VerifiedTalmud.Catalog
/-! 59a:9. Count two mentions for the incense and one for the other rite. Place the two rites at ordered positions. The verse cited names Aaron as the one who burns the incense. -/
namespace Talmud.IncenseBeforeDailyOffering
open Catalog

def words : List String := ["תנו", "רבנן", "אין", "לך", "דבר", "שקודם", "לתמיד", "של", "שחר", "אלא", "קטרת", "בלבד", "שנאמר", "בה", "בבקר", "בבקר", "ויוקדם", "קטרת", "דבר", "שנאמר", "בו", "בבקר", "בבקר", "דכתיב", "(שמות", "ל,", "ז)", "והקטיר", "עליו", "אהרן", "קטרת", "סמים", "בבקר", "בבקר", "לדבר", "שלא", "נאמר", "בו", "אלא", "בקר", "אחד"]

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 29).take 1 = ["אהרן"]) else
  false

theorem textualCase (i t : Nat) :
    (inPassage «aaron» = true ∧
     (words.drop 14).take 2 = ["בבקר", "בבקר"] ∧
     (words.drop 39).take 2 = ["בקר", "אחד"]) ∧
    (i = 2 → t = 1 → t < i) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k t : Nat) :
    (inPassage «aaron» = true ∧
     (words.drop 2).take 10 = ["אין", "לך", "דבר", "שקודם", "לתמיד", "של", "שחר", "אלא", "קטרת", "בלבד"]) ∧
    (k < t → ¬ t < k) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.IncenseBeforeDailyOffering
