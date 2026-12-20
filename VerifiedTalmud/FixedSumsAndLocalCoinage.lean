import VerifiedTalmud.Catalog
/-! 11b:7. Rav Yehuda reports Rav Asi’s rule. With all fixed amounts in the same standard, thirty units are six firstborn redemptions and one hundred units equal two of the fifty-unit fines. These ratios alone cannot distinguish the standards. Count half-zuz units. The following example contrasts four zuz with half a zuz. For any positive number of sela, the standards now differ by a factor of eight, which the ratios within the Torah list could not establish. -/
namespace Talmud.FixedSumsAndLocalCoinage
open Catalog

def words : List String := ["מאי", "קמ\"ל", "תנינא", "חמש", "סלעים", "של", "בן", "שלשים", "של", "עבד", "חמשים", "של", "אונס", "ושל", "מפתה", "מאה", "של", "מוציא", "שם", "רע", "כולם", "בשקל", "הקודש", "במנה", "צורי"]
def context11bp6 : List String := ["אלא", "אי", "איתמר", "הכי", "איתמר", "אמר", "רב", "יהודה", "אמר", "רב", "אסי", "כל", "כסף", "קצוב", "האמור", "בתורה", "כסף", "צורי", "ושל", "דבריהם", "כסף", "מדינה"]
def context11bp8 : List String := ["ושל", "דבריהם", "כסף", "מדינה", "איצטריכא", "ליה", "דלא", "תנן", "דתניא", "התוקע", "לחבירו", "נותן", "לו", "סלע", "ולא", "תימא", "מאי", "סלע", "ארבע", "זוזי", "אלא", "מאי", "סלע", "פלגא", "דזוזא", "דעבידי", "אינשי", "דקרו", "לפלגא", "דזוזא", "איסתירא"]


def halfZuz (tyrian : Bool) (sela : Nat) := if tyrian then 8*sela else sela

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context11bp6.drop 5).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-assi» then decide ((context11bp6.drop 8).take 3 = ["אמר", "רב", "אסי"]) else
  false

theorem schedule (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-assi» = true ∧
     (context11bp6.drop 11).take 7 = ["כל", "כסף", "קצוב", "האמור", "בתורה", "כסף", "צורי"] ∧
     (words.drop 3).take 17 = ["חמש", "סלעים", "של", "בן", "שלשים", "של", "עבד", "חמשים", "של", "אונס", "ושל", "מפתה", "מאה", "של", "מוציא", "שם", "רע"]) ∧
    (halfZuz t 30 = 6 * halfZuz t 5 ∧ halfZuz t 100 = 2 * halfZuz t 50) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem newInformation (n : Nat) :
    (inPassage «rav-assi» = true ∧
     (context11bp8.drop 16).take 4 = ["מאי", "סלע", "ארבע", "זוזי"] ∧
     (context11bp8.drop 22).take 3 = ["סלע", "פלגא", "דזוזא"] ∧
     (words.drop 20).take 5 = ["כולם", "בשקל", "הקודש", "במנה", "צורי"]) ∧
    (halfZuz true n = 8 * halfZuz false n ∧ (halfZuz true n = halfZuz false n ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [halfZuz] <;> omega

end Talmud.FixedSumsAndLocalCoinage
