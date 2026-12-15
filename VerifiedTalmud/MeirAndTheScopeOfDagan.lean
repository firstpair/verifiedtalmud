import VerifiedTalmud.Catalog
/-! 7:2:2. Use the preceding Mishnah’s examples. The extra class represents eligible field crops outside the five grains, excluding fruit and vegetables. The Rabbis restrict the term to the five grains. Test both readings on the same food. -/
namespace Talmud.MeirAndTheScopeOfDagan
open Catalog

def words : List String := ["הלכה:", "הַנּוֹדֵר", "כו׳.", "מַה", "טַעֲמָא", "דְּרִבִּי", "מֵאִיר.", "דְּגָנָה", "דְאַרְעָא.", "מַה", "טַעֲמוֹן", "דְּרַבָּנִין.", "דְּגָנָה", "מֵעֲבוּרָה."]

abbrev forbidden (meir five otherCrop : Bool) := five || (meir && otherCrop)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 5).take 2 = ["דְּרִבִּי", "מֵאִיר."]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 6 = ["מַה", "טַעֲמָא", "דְּרִבִּי", "מֵאִיר.", "דְּגָנָה", "דְאַרְעָא."]) ∧
    (forbidden true false x = x) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (f x : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 5 = ["מַה", "טַעֲמוֹן", "דְּרַבָּנִין.", "דְּגָנָה", "מֵעֲבוּרָה."]) ∧
    ((forbidden true f x ≠ forbidden false f x) ↔ f = false ∧ x = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases x <;> decide

end Talmud.MeirAndTheScopeOfDagan
