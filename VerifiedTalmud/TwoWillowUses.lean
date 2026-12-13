import VerifiedTalmud.Catalog
/-! 3:3:2. Abba Shaul reads the plural as two applications. Count requirements, not stems. -/
namespace Talmud.TwoWillowUses
open Catalog

def words : List String := ["אַבָּא", "שָׁאוּל", "אוֹמֵר.", "עַרְבֵי", "נָחַל", "שְׁתַּיִם.", "עֲרָבָה", "לְלוּלָב", "וַעֲרָבָה", "לַמִּקְדָּשׁ."]

inductive Rite where | lulav | temple deriving DecidableEq
def uses (p : Person) := if p = «abba-shaul» then [Rite.lulav,.temple] else []
theorem both : (uses «abba-shaul»).Nodup ∧ (uses «abba-shaul»).length = 2 ∧ words[7]? ≠ words[9]? := by decide
theorem minimal (l : List Rite) (h : ∀ r ∈ uses «abba-shaul», r ∈ l) : 2 ≤ l.length := by
  have a := h .lulav (by decide)
  have b := h .temple (by decide)
  cases l with
  | nil => simp at a
  | cons x xs =>
    cases xs with
    | nil => simp at a b; grind
    | cons => simp

end Talmud.TwoWillowUses
