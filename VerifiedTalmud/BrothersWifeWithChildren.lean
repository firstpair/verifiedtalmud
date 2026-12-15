import VerifiedTalmud.Catalog
/-! 1:5:5. The first flag marks a brother’s wife, the second children from a brother. Is the brother’s wife not his sister-in-law? Where she had children from a brother she is forbidden as a brother’s wife and not available for levirate marriage. -/
namespace Talmud.BrothersWifeWithChildren
open Catalog

def words : List String := ["וְאֵשֶׁת", "אָח", "לֹא", "יְבִמְתּוֹ", "הִיא.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "תִּיפְתָּר", "שֶׁהָיָה", "לָהּ", "בָּנִים", "מֵאַחִים."]

abbrev forbiddenSister (brothersWife hadChildren : Bool) : Bool := brothersWife && hadChildren

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 6).take 4 = ["רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 0).take 5 = ["וְאֵשֶׁת", "אָח", "לֹא", "יְבִמְתּוֹ", "הִיא."]) ∧
    (forbiddenSister false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 10).take 5 = ["תִּיפְתָּר", "שֶׁהָיָה", "לָהּ", "בָּנִים", "מֵאַחִים."]) ∧
    (forbiddenSister true true = true ∧ forbiddenSister true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrothersWifeWithChildren
