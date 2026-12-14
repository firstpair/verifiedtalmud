import VerifiedTalmud.Catalog
/-! 1:7:3. The first flag marks that he transgressed and built the dome. The second selects Rabbi Lazar’s view. He finds it unreasonable, since the whole dome depends on that part. Rabbi Mana is not modeled because two sages bear the name. -/
namespace Talmud.BuiltTheIdolDome
open Catalog

def words : List String := ["עָבַר", "וּבָנָה.", "רִבִּי", "לָעְזָר", "אָמַר.", "מוּתָּר.", "אָמַר", "רִבִּי", "מָנָא.", "לֹא", "מִסְתַּבְּרָא", "כְּאָהֵין", "סוֹבָרָה", "דְלֹא", "אָסוּר", "דְּהוּא", "חַיֵיד", "כָּל", "הָדָא", "כִיפְתָּא."]

abbrev allowed (transgressed followLazar : Bool) := !transgressed || followLazar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 3 = ["רִבִּי", "לָעְזָר", "אָמַר."]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 2 = ["עָבַר", "וּבָנָה."]) ∧
    (allowed true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 9).take 2 = ["לֹא", "מִסְתַּבְּרָא"]) ∧
    (allowed true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuiltTheIdolDome
