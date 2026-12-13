import VerifiedTalmud.Catalog
/-! 79a:13. The argument contests the applicability of the same reason. Under a transfer rule requiring a common rationale, a retraction in the first case with none in the second rules out that common premise. If the first concession is withheld, neither choice of the common-rationale premise transfers it. The published distinction matters precisely when the concession is granted. -/
namespace Talmud.RabbahAndTheLimitsOfTheRetraction
open Catalog

def words : List String := ["ואיכא", "דאמרי", "אף", "על", "גב", "דהדר", "ביה", "ר'", "אליעזר", "לגביה", "דרבי", "יהושע", "רבה", "לגביה", "דרבא", "לא", "הדר", "ביה", "התם", "הוא", "דקאמר", "ליה", "נדוננו", "משלא", "לשמו", "אבל", "הכא", "אי", "דיינת", "ליה", "משלא", "לשמו", "אם", "עלתה", "לא", "תרד:"]

def analogous (shared follows : Bool) := shared && follows

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 12).take 1 = ["רבה"]) else
  if p = «rava» then decide ((words.drop 14).take 1 = ["דרבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 1 = ["אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 10).take 2 = ["דרבי", "יהושע"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 2 = ["דהדר", "ביה"] ∧
     (words.drop 12).take 6 = ["רבה", "לגביה", "דרבא", "לא", "הדר", "ביה"] ∧
     (words.drop 25).take 2 = ["אבל", "הכא"]) ∧
    ((r = true ∧ analogous s r = false) ↔ r = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 22).take 3 = ["נדוננו", "משלא", "לשמו"] ∧
     (words.drop 27).take 5 = ["אי", "דיינת", "ליה", "משלא", "לשמו"] ∧
     (words.drop 32).take 4 = ["אם", "עלתה", "לא", "תרד:"]) ∧
    (analogous true f ≠ analogous false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RabbahAndTheLimitsOfTheRetraction
