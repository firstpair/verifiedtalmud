import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25a:9–10. Only when they are arranged like towers; the baraita gives three coins one on another as the example. Whatever is not arranged like towers is called scattered, and scattered coins belong to the finder. -/
namespace Talmud.CoinsStackedLikeTowers
open Catalog

def paragraph9 : List String := ["שלשה", "מטבעות", "זה", "על", "גב", "זה:", "אמר", "רבי", "יצחק", "מגדלאה", "והוא", "שעשויין", "כמגדלין", "תניא", "נמי", "הכי", "מצא", "מעות", "מפוזרות", "הרי", "אלו", "שלו", "עשויין", "כמגדלים", "חייב", "להכריז", "ואלו", "הן", "עשויין", "כמגדלים", "שלשה", "מטבעין", "זה", "על", "גב", "זה"]
def paragraph10 : List String := ["הא", "גופא", "קשיא", "אמרת", "מצא", "מעות", "מפוזרות", "הרי", "אלו", "שלו", "הא", "משלחפי", "שלחופי", "חייב", "להכריז", "אימא", "סיפא", "עשויין", "כמגדלין", "חייב", "להכריז", "הא", "משלחפי", "שלחופי", "הרי", "אלו", "שלו", "תנא", "כל", "שאין", "עשויין", "כמגדלין", "מפוזרות", "קרי", "להו"]

def words : List String := paragraph9 ++ paragraph10
abbrev mustProclaim (likeTower : Bool) (coins : Nat) : Bool := likeTower && decide (coins ≥ 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-of-migdal» then decide ((words.drop 8).take 2 = ["יצחק", "מגדלאה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak-of-migdal» = true ∧
     (words.drop 10).take 3 = ["והוא", "שעשויין", "כמגדלין"]) ∧
    (mustProclaim true 3 = true ∧ mustProclaim true 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak-of-migdal» = true ∧
     (words.drop 64).take 7 = ["כל", "שאין", "עשויין", "כמגדלין", "מפוזרות", "קרי", "להו"]) ∧
    (mustProclaim false 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoinsStackedLikeTowers
