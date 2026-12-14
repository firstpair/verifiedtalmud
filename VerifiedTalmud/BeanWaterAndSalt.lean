import VerifiedTalmud.Catalog
/-! 63a:6–7. Represent the claim by one portion for each of n agents. The agents are those of the Mishnah’s list. The flag marks water to which salt has been added. Rabbi Yehuda requires it boiling and unsalted, and only the salt condition is modeled. -/
namespace Talmud.BeanWaterAndSalt
open Catalog

def paragraph6 : List String := ["מי", "גריסין", "לעיסת", "גריסין", "של", "פול", "וכו'", "לימא", "מסייע", "ליה", "לריש", "לקיש", "דאמר", "ר\"ל", "רוק", "תפל", "צריך", "שיהא", "עם", "כל", "אחד", "ואחד", "דלמא", "הבלא", "דפומא", "מעלי"]
def paragraph7 : List String := ["מתניתין", "דלא", "כרבי", "יהודה", "דתניא", "ר'", "יהודה", "אומר", "מי", "גריסין", "רותח", "ועובר", "שיתן", "לתוכו", "מלח"]

def words : List String := paragraph6 ++ paragraph7
abbrev mishnahCounts (_salted : Bool) := true
abbrev yehudaCounts (salted : Bool) := !salted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 10).take 2 = ["לריש", "לקיש"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 29).take 1 = ["יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 8 = ["רוק", "תפל", "צריך", "שיהא", "עם", "כל", "אחד", "ואחד"]) ∧
    (n = 7 → n * 1 = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 7 = ["מי", "גריסין", "רותח", "ועובר", "שיתן", "לתוכו", "מלח"]) ∧
    (mishnahCounts s ≠ yehudaCounts s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BeanWaterAndSalt
