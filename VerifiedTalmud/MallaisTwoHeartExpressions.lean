import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 139a:14. Mallai links joy within Aaron’s heart to the breastpiece worn upon his heart. Aaron is supplied by the aligned commentary. Distinguish the reward from its stated occasion by the preposition in the two phrases. -/
namespace Talmud.MallaisTwoHeartExpressions
open Catalog

def words : List String := ["ואמר", "רבי", "מלאי", "בשכר", "(שמות", "ד,", "יד)", "וראך", "ושמח", "בלבו", "זכה", "לחשן", "המשפט", "על", "לבו:"]

inductive Relation where | within | upon deriving DecidableEq
abbrev heart (reward : Bool) := if reward then Relation.upon else Relation.within

def inPassage (p : Person) : Bool :=
  if p = «rabbi-malai» then decide ((words.drop 1).take 2 = ["רבי", "מלאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-malai» = true ∧
     (words.drop 7).take 3 = ["וראך", "ושמח", "בלבו"] ∧
     (words.drop 10).take 5 = ["זכה", "לחשן", "המשפט", "על", "לבו:"]) ∧
    (heart false = .within ∧ heart true = .upon) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-malai» = true ∧
     (words.drop 3).take 1 = ["בשכר"] ∧
     (words.drop 8).take 2 = ["ושמח", "בלבו"] ∧
     (words.drop 13).take 2 = ["על", "לבו:"]) ∧
    (heart r = .upon ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MallaisTwoHeartExpressions
