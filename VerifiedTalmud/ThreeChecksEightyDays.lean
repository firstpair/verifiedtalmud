import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 80a:4. Treat the eighty days as a whole number of days shared among three examinations. Suppose three intervals exactly fill the eighty days. This spacing is a modeling assumption, as the text does not fix the days. -/
namespace Talmud.ThreeChecksEightyDays
open Catalog

def words : List String := ["מתיב", "רב", "מרי", "רבי", "חנינא", "בן", "אנטיגנוס", "אומר", "בודקין", "אותו", "שלש", "פעמים", "בתוך", "שמונים", "יום"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 4).take 3 = ["חנינא", "בן", "אנטיגנוס"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-mari» then decide ((words.drop 1).take 2 = ["רב", "מרי"]) else
  false

theorem textualCase (k d : Nat) :
    (participant «rav-mari» = true) ∧
    ((inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 8).take 7 = ["בודקין", "אותו", "שלש", "פעמים", "בתוך", "שמונים", "יום"]) ∧
    (k = 3 → d = 80 → k * 26 ≤ d ∧ d < k * 27)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Nat) :
    (participant «rav-mari» = true) ∧
    ((inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 10).take 5 = ["שלש", "פעמים", "בתוך", "שמונים", "יום"]) ∧
    (a + b + c = 80 → 27 ≤ a ∨ 27 ≤ b ∨ 27 ≤ c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeChecksEightyDays
