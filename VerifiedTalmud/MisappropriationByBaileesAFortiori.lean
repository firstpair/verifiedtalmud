import VerifiedTalmud.Catalog
/-! 41b:5–6. Bailees: 0 a borrower, 1 an unpaid bailee, 2 a paid bailee. A borrower, who acts with the owner’s consent, is liable for misappropriation; the bailees follow a fortiori. The flag says the owner works with him. Without it one would infer that, like a borrower, bailees are exempt when the owner works with them; the verse prevents that inference. -/
namespace Talmud.MisappropriationByBaileesAFortiori
open Catalog

def paragraph5 : List String := ["רבא", "אמר", "לא", "תאמר", "שליחות", "יד", "לא", "בשומר", "חנם", "ולא", "בשומר", "שכר", "ותיתי", "משואל", "ומה", "שואל", "דלדעת", "בעלים", "קא", "עביד", "שלח", "בה", "יד", "חייב", "שומר", "חנם", "ושומר", "שכר", "לא", "כל", "שכן"]
def paragraph6 : List String := ["למה", "נאמר", "חדא", "לומר", "לך", "שליחות", "יד", "אין", "צריכה", "חסרון", "ואידך", "שלא", "תאמר", "דיו", "לבא", "מן", "הדין", "להיות", "כנדון", "מה", "שואל", "בבעלים", "פטור", "אף", "שומר", "חנם", "ושומר", "שכר", "בבעלים", "פטור"]

def words : List String := paragraph5 ++ paragraph6
abbrev misLiable (bailee : Nat) (withOwner : Bool) : Bool := decide (bailee ≤ 2) && !withOwner

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 12 = ["רבא", "אמר", "לא", "תאמר", "שליחות", "יד", "לא", "בשומר", "חנם", "ולא", "בשומר", "שכר"]) ∧
    (misLiable 0 false = true ∧ misLiable 1 false = true ∧ misLiable 2 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 50).take 11 = ["מה", "שואל", "בבעלים", "פטור", "אף", "שומר", "חנם", "ושומר", "שכר", "בבעלים", "פטור"]) ∧
    (∀ b, misLiable b true = false) := by
  refine ⟨by decide, ?_⟩
  intro b; simp [misLiable]

end Talmud.MisappropriationByBaileesAFortiori
