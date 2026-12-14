import VerifiedTalmud.Catalog
/-! 1:3:23. The first flag marks second-tithe money of demai, the second of certainly untithed produce. So far the rule is stated for demai. Even to certain produce; money of neither kind is not covered. -/
namespace Talmud.DemaiTitheMoney
open Catalog

def words : List String := ["רִבִּי", "בּוּן", "בַּר", "חִיָיא", "בְּעָא", "קוֹמֵי", "רִבִּי", "זְעִירָא", "עַד", "כְדוֹן", "בְּכֶסֶף", "מַעֲשֵׂר", "שֶׁל", "דְּמַאי", "אֲפִילוּ", "בְּוַדַּאי."]

abbrev ruleExtends (demai certain : Bool) := demai || certain

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 0).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיא"]) else
  if p = «rav-zera» then decide ((words.drop 6).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 8).take 6 = ["עַד", "כְדוֹן", "בְּכֶסֶף", "מַעֲשֵׂר", "שֶׁל", "דְּמַאי"]) ∧
    (ruleExtends true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 12).take 3 = ["שֶׁל", "דְּמַאי", "אֲפִילוּ"]) ∧
    (ruleExtends false true = true ∧ ruleExtends false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DemaiTitheMoney
