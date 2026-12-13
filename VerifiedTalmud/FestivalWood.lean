import VerifiedTalmud.Catalog
/-! 9a:3. TEXT A seven-day restriction transmitted by Sheshet in Akiva’s name. -/
namespace Talmud.FestivalWood
open Catalog

def words : List String := ["ובית", "הלל", "ההוא", "מיבעי", "ליה", "לכדרב", "ששת", "דאמר", "רב", "ששת", "משום", "ר\"ע", "מנין", "לעצי", "סוכה", "שאסורין", "כל", "שבעה", "ת\"ל", "חג", "הסוכות", "שבעת", "ימים", "לה'"]

def spanOf (p q : Person) (n : Nat) := p = «rav-sheshet» ∧ q = «rabbi-akiva» ∧ words[9]? = some "ששת" ∧
  words[17]? = some "שבעה" ∧ words[21]? = some "שבעת" ∧ n = 7

theorem duration : spanOf «rav-sheshet» «rabbi-akiva» 7 ∧ words[10]? = some "משום" ∧ words[22]? = some "ימים" := by
  unfold spanOf; decide

theorem afterOne (n r : Nat) (h : spanOf «rav-sheshet» «rabbi-akiva» n) : 1+r = n ↔ r = 6 := by
  unfold spanOf at h; omega

end Talmud.FestivalWood
