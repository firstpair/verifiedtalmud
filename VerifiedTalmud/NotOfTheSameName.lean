import VerifiedTalmud.Catalog
/-! 34a:4. If it was Shabbat and he carried the olive-bulk out in his mouth, he is liable another offering. The first flag marks Rabbi Meir’s view, the second carrying on Shabbat. It is not of the same category as the eating prohibitions being counted, so it is not added. The flag marks a prohibition of the same category. -/
namespace Talmud.NotOfTheSameName
open Catalog

def words : List String := ["ר'", "מאיר", "אומר", "אם", "היתה", "שבת", "והוציאו", "בפיו", "חייב", "אמרו", "לו", "אינו", "מן", "השם"]

abbrev extraOffering (meir carriedOnShabbat : Bool) : Nat := if meir && carriedOnShabbat then 1 else 0
abbrev counted (sameCategory : Bool) : Bool := sameCategory

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 3 = ["מאיר", "אומר", "אם"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 6 = ["אם", "היתה", "שבת", "והוציאו", "בפיו", "חייב"]) ∧
    (extraOffering true true = 1 ∧ extraOffering false c = 0) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 5 = ["אמרו", "לו", "אינו", "מן", "השם"]) ∧
    (counted false = false ∧ counted true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotOfTheSameName
