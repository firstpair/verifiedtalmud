import VerifiedTalmud.Catalog
/-! 2:2:3. The first flag marks trimming outgrowths, the second dusting; either is listed as allowed. 1 stands for the colleagues’ forked support, 2 for Rebbi Yose’s hanging stone. Rebbi Yose of the Jerusalem Talmud is rabbi-yose-b-zevida by the project convention; this identification is assumed. -/
namespace Talmud.ColleaguesForkRebbiYoseStone
open Catalog

def words : List String := ["מְיַבְּלִין", "מַעֲבִירִין", "אֶת", "הַיְּבוֹלֶת.", "מְפָרְקִין", "בֶּעָלִין.", "מְאַבְּקִין", "עוֹשֶׂה", "לָהּ", "אָבָק.", "מְעַשְּׁנִין", "מַתְנִינָן", "לָהּ", "תַּנֵּי", "מְכַוְונִין", "מְצַדְּדִין", "מְכַוְונִין", "לָהּ", "מִצְּדָדִין.", "חֲבֵרַיָיא", "אָמְרֵי", "עוֹשֶׂה", "לָהּ", "דִּיקְרָן.", "רִבִּי", "יוֹסָה", "אוֹמֵר", "תּוֹלֶה", "לָהּ", "אֶבֶן."]

abbrev permittedWork (trims dusts : Bool) : Bool := trims || dusts
abbrev support (colleagues : Bool) : Nat := if colleagues then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 25).take 1 = ["יוֹסָה"]) else
  false

theorem textualCase (t d : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 0).take 3 = ["מְיַבְּלִין", "מַעֲבִירִין", "אֶת"]) ∧
    (permittedWork true d = true ∧ permittedWork t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 24).take 5 = ["רִבִּי", "יוֹסָה", "אוֹמֵר", "תּוֹלֶה", "לָהּ"]) ∧
    (support false = 2 ∧ support true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ColleaguesForkRebbiYoseStone
