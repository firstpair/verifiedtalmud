import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5a:14. Kontrokos questions Rabban Yohanan ben Zakkai at 5a:8–12. At 5a:15 the 1775 shekels equal seventy-one ordinary maneh. Use sixty maneh per talent and twenty-five shekels per ordinary maneh. Following 5a:15–16, a remainder reported in shekels must fall below a talent under the proposed inference. This distinguishes one from two without ruling out larger multiples by arithmetic alone. -/
namespace Talmud.TheSanctuaryManehAndTheSilverRemainder
open Catalog

def words : List String := ["ודקא\"ל", "מנה", "של", "קודש", "כפול", "היה", "מנא", "ליה"]

def context5ap8 : List String := ["שאל", "קונטרוקוס", "השר", "את", "רבן", "יוחנן", "בן", "זכאי", "בפרטן", "של", "לוים", "אתה", "מוצא", "עשרים", "ושנים", "אלף", "ושלש", "מאות", "בכללן", "אתה", "מוצא", "עשרים", "ושנים", "אלף", "ושלש", "מאות", "להיכן", "הלכו"]
abbrev belowTalent2044 (coins unit : Nat) := coins < 60 * unit
def inPassage (p : Person) : Bool :=
  if p = «kontrokos-the-officer» then decide ((context5ap8.drop 1).take 2 = ["קונטרוקוס", "השר"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((context5ap8.drop 4).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase (q r : Nat) :
    (inPassage «kontrokos-the-officer» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 1).take 5 = ["מנה", "של", "קודש", "כפול", "היה"]) ∧
    (r < 60 → (25 * (60*q + r) = 1775 ↔ q = 1 ∧ r = 11)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Nat) :
    (inPassage «kontrokos-the-officer» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 1).take 7 = ["מנה", "של", "קודש", "כפול", "היה", "מנא", "ליה"]) ∧
    (belowTalent2044 1775 (25*k) ↔ 2 ≤ k) := by
  refine ⟨by decide, ?_⟩
  unfold belowTalent2044
  omega

end Talmud.TheSanctuaryManehAndTheSilverRemainder
