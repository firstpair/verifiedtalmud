import VerifiedTalmud.Catalog
/-! 3:3:3. Enough to make a dough and return. Twice. -/
namespace Talmud.MakeADoughAndReturn
open Catalog

def words : List String := ["כְּדֵי", "לַעֲשׂוֹת", "עִיסָּה", "וְלַחֲזוֹר", "כְּדֵי", "לַעֲשׂוֹת", "עִיסָּה", "וְלַחֲזוֹר."]

abbrev repeats2816 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 4 = ["כְּדֵי", "לַעֲשׂוֹת", "עִיסָּה", "וְלַחֲזוֹר"]) ∧
    (repeats2816 > 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["כְּדֵי", "לַעֲשׂוֹת", "עִיסָּה", "וְלַחֲזוֹר."]) ∧
    (repeats2816 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MakeADoughAndReturn
