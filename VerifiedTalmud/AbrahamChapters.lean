import VerifiedTalmud.Catalog
/-! 14b:6. Arithmetic internal to Rav Ḥisda’s comparison, without inferring historical survival of chapters. -/
namespace Talmud.AbrahamChapters
open Catalog

def words : List String := ["דאברהם", "אבינו", "ד'", "מאה", "פירקי", "הויין", "ואנן", "חמשה", "תנן"]

def number (x : List String) := if x = ["ד'","מאה"] then 4*100 else if x = ["חמשה"] then 5 else 0
def chapters (who : Person) := if who = «abraham» then number (words.drop 2 |>.take 2)
  else if who = «rav-chisda» then number (words.drop 7 |>.take 1) else 0
theorem contrast : chapters «abraham» = 400 ∧ chapters «rav-chisda» = 5 ∧
    chapters «abraham» - chapters «rav-chisda» = 395 := by decide
theorem copies (n : Nat) : n * chapters «rav-chisda» = chapters «abraham» ↔ n = 80 := by
  rw [contrast.1,contrast.2.1]; omega
theorem bounds (n : Nat) : n * chapters «rav-chisda» < chapters «abraham» ↔ n < 80 := by
  rw [contrast.1,contrast.2.1]; omega

end Talmud.AbrahamChapters
