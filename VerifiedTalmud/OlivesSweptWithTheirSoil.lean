import VerifiedTalmud.Catalog
/-! 8:5:3. The first flag marks trees swept away with their soil, the second that each claims the growth. Rav Huna sets the mishna where the river carried the trees with their soil. He says the years of orlah are at issue between them; the model counts them as the three years of orlah, which the passage itself does not number. -/
namespace Talmud.OlivesSweptWithTheirSoil
open Catalog

def words : List String := ["רַב", "הוּנָא", "אָמַר.", "בְּשֶׁשָּׁטְפָן", "בְּגוּשֵׁיהֶן.", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "אָמַר.", "שְׁנֵי", "עָרְלָה", "בֵּינֵיהֶן."]

abbrev splitsYield (sweptWithSoil bothClaim : Bool) : Bool := sweptWithSoil && bothClaim
abbrev disputedYears (yoseView : Bool) : Nat := if yoseView then 3 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 3 = ["רַב", "הוּנָא", "אָמַר."]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 5).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 3).take 2 = ["בְּשֶׁשָּׁטְפָן", "בְּגוּשֵׁיהֶן."]) ∧
    (splitsYield s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 10).take 3 = ["שְׁנֵי", "עָרְלָה", "בֵּינֵיהֶן."]) ∧
    (disputedYears true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OlivesSweptWithTheirSoil
