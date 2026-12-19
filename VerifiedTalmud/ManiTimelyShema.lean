import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10b:36. Rabbi Mani takes the comparison to put late recitation on the level of reading Torah. The ranks encode order alone. On this inference only timely Shema has the advantage among these three readings. The text gives no further identifier for Mani. -/
namespace Talmud.ManiTimelyShema
open Catalog

def words : List String := ["א\"ר", "מני", "גדול", "הקורא", "ק\"ש", "בעונתה", "יותר", "מהעוסק", "בתורה", "מדקתני", "הקורא", "מכאן", "ואילך", "לא", "הפסיד", "כאדם", "הקורא", "בתורה", "מכלל", "דקורא", "בעונתה", "עדיף:"]

inductive Reading where
  | timely | late | study
  deriving DecidableEq
def rank : Reading → Nat
  | .timely => 1
  | .late | .study => 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mani-unspecified-bavli» then decide ((words.drop 0).take 2 = ["א\"ר", "מני"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-mani-unspecified-bavli» = true ∧
     (words.drop 10).take 8 = ["הקורא", "מכאן", "ואילך", "לא", "הפסיד", "כאדם", "הקורא", "בתורה"]) ∧
    (rank .late = rank .study) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Reading) :
    (inPassage «rabbi-mani-unspecified-bavli» = true ∧
     (words.drop 18).take 4 = ["מכלל", "דקורא", "בעונתה", "עדיף:"]) ∧
    (rank r > rank .study ↔ r = .timely) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ManiTimelyShema
