import VerifiedTalmud.Catalog
/-! 13a:6. Equal meal portions, measured in whole units. The rule is applied to pure teruma reserved when the fourteenth falls on Shabbat. -/
namespace Talmud.BartotaTwoMeals
open Catalog

def words : List String := ["ואיבעי'", "אימא", "רב", "דאמר", "כי", "האי", "תנא", "דתני'", "ארבעה", "עשר", "שחל", "להיות", "בשבת", "מבערין", "את", "הכל", "מלפני", "השבת", "ושורפין", "תרומות", "טמאות", "תלויות", "וטהורו'", "ומשיירין", "מן", "הטהורו'", "מזון", "שתי", "סעודות", "כדי", "לאכול", "עד", "ד'", "שעות", "דברי", "רבי", "אלעזר", "בן", "יהודה", "איש", "ברתותא", "שאמר", "משום", "ר'", "יהושע"]

def reserve (portion : Nat) := 2 * portion
def available (pure portion : Nat) := reserve portion ≤ pure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yehudah-of-bartota» then decide ((words.drop 35).take 6 = ["רבי", "אלעזר", "בן", "יהודה", "איש", "ברתותא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 42).take 3 = ["משום", "ר'", "יהושע"]) else
  false

theorem oneLeft (p : Nat) :
    (inPassage «rabbi-elazar-b-yehudah-of-bartota» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 23).take 6 = ["ומשיירין", "מן", "הטהורו'", "מזון", "שתי", "סעודות"]) ∧
    (reserve p - p = p) := by
  refine ⟨by decide, ?_⟩
  unfold reserve
  omega

theorem enough (p supply : Nat) :
    (inPassage «rabbi-elazar-b-yehudah-of-bartota» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 5 = ["ארבעה", "עשר", "שחל", "להיות", "בשבת"] ∧
     (words.drop 26).take 3 = ["מזון", "שתי", "סעודות"]) ∧
    (available supply p ↔ p ≤ supply ∧ p ≤ supply - p) := by
  refine ⟨by decide, ?_⟩
  unfold available reserve
  omega

end Talmud.BartotaTwoMeals
