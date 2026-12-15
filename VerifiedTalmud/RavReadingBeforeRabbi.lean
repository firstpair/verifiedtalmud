import VerifiedTalmud.Catalog
/-! 87a:17. The flag marks the reciting of a portion. Rav recited before Rabbi Yehuda HaNasi. The flag marks the reader. Rav read the portion; Rabbi listened. -/
namespace Talmud.RavReadingBeforeRabbi
open Catalog

def words : List String := ["רב", "הוה", "פסיק", "סידרא", "קמיה", "דרבי", "עייל"]

abbrev recitedBefore (reader : Person) (teacher : Person) (portion : Bool) : Bool := decide (reader = «rav») && decide (teacher = «rabi») && portion
abbrev reciterOf (reads : Bool) : Person := if reads then «rav» else «rabi»

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["רב"]) else
  if p = «rabi» then decide ((words.drop 5).take 1 = ["דרבי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 6 = ["רב", "הוה", "פסיק", "סידרא", "קמיה", "דרבי"]) ∧
    (recitedBefore «rav» «rabi» p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 4 = ["רב", "הוה", "פסיק", "סידרא"]) ∧
    (reciterOf true = «rav» ∧ reciterOf false = «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavReadingBeforeRabbi
