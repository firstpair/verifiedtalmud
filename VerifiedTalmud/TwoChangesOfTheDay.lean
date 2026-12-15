import VerifiedTalmud.Catalog
/-! 1:6:4. Twice: the model counts one check at each of the two changes of the day, morning and evening. Rebbi Yose ben Rebbi Bun ties the two checks to the two times the day changes for creatures. -/
namespace Talmud.TwoChangesOfTheDay
open Catalog

def words : List String := ["פַּעֲמַיִים", "הִיא", "צְרִיכָה", "לִהְיוֹת", "בּוֹדֶקֶת", "כול׳.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "כְּנֶגֶד", "שְׁנֵי", "פְעָמִים", "שֶׁהַיּוֹם", "מִשְׁתַּנֶּה", "עַל", "הַבִּרְיוֹת."]

abbrev checksNeeded (morning evening : Bool) : Nat := (if morning then 1 else 0) + (if evening then 1 else 0)
abbrev explains (p : Person) (changes : Nat) : Bool := decide (p = «rebbi-yose-b-rebbu-abun») && decide (changes = 2)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 7).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 0).take 5 = ["פַּעֲמַיִים", "הִיא", "צְרִיכָה", "לִהְיוֹת", "בּוֹדֶקֶת"]) ∧
    (checksNeeded true true = 2 ∧ checksNeeded true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 11).take 5 = ["כְּנֶגֶד", "שְׁנֵי", "פְעָמִים", "שֶׁהַיּוֹם", "מִשְׁתַּנֶּה"]) ∧
    (explains «rebbi-yose-b-rebbu-abun» 2 = true ∧ explains «rebbi-yose-b-rebbu-abun» 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoChangesOfTheDay
