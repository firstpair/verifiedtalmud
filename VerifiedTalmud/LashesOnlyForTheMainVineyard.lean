import VerifiedTalmud.Catalog
/-! 7:2:7. The first flag marks the main vineyard, the second that it was sown. One is whipped only for the main vineyard. Jerusalem Talmud Rebbi Yose is taken to be rabbi-yose-b-zevida, as the project assumes. The flags are as before. Sowing in the main vineyard is punishable. -/
namespace Talmud.LashesOnlyForTheMainVineyard
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "אֵין", "לוֹקִין", "אֶלָּא", "עַל", "עִיקַּר", "הַכֶּרֶם."]

abbrev lashes (mainVineyard sown : Bool) : Bool := mainVineyard && sown

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 3).take 4 = ["אֵין", "לוֹקִין", "אֶלָּא", "עַל"]) ∧
    (lashes false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 6).take 2 = ["עַל", "עִיקַּר"]) ∧
    (lashes true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LashesOnlyForTheMainVineyard
