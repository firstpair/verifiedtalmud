import VerifiedTalmud.Catalog
/-! 7:8:2. The flag says half of the heave was separated from another place, the number the portions he would otherwise take. Rebbi Cohen, in the name of the rabbis of Caesarea, explains the single portion. When half was separated from another place, he takes only one of the two. -/
namespace Talmud.HalfTheHeaveSeparatedElsewhere
open Catalog

def words : List String := ["הלכה:", "וְיִטּוֹל", "שְׁתַּיִם.", "רִבִּי", "כֹהֵן", "בְּשֵׁם", "רַבָּנִין", "דְּקֵיסָרִין", "בְּשֶׁהִפְרִישׁ", "חֶצְיָין", "מִמָּקוֹם", "אַחֵר."]

abbrev portionsTaken (halfElsewhere : Bool) (base : Nat) : Nat := if halfElsewhere then base / 2 else base

def inPassage (p : Person) : Bool :=
  if p = «rabbi-kohen» then decide ((words.drop 3).take 2 = ["רִבִּי", "כֹהֵן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-kohen» = true ∧
     (words.drop 3).take 4 = ["רִבִּי", "כֹהֵן", "בְּשֵׁם", "רַבָּנִין"]) ∧
    (portionsTaken false 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-kohen» = true ∧
     (words.drop 8).take 3 = ["בְּשֶׁהִפְרִישׁ", "חֶצְיָין", "מִמָּקוֹם"]) ∧
    (portionsTaken true 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfTheHeaveSeparatedElsewhere
