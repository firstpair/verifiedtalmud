import VerifiedTalmud.Catalog
/-! 2:7:4. Model only the change in classification reported by Rabbi Yonah of Bostra. Before gourds form the ordinary vegetable test has no effect. For any fixed treatment of vegetables, formation changes the outcome precisely if that treatment entails tithing. -/
namespace Talmud.BostraGourdTransition
open Catalog

def words : List String := ["רִבִּי", "יוֹנָה", "בוֹצְרָיָיא", "אָמַר", "קרמולין", "פְּטוּרִין", "מִן", "הַמַּעֲשֵׂר.", "הָדָא", "דְתֵימַר", "עַד", "שֶׁלֹּא", "עָשׂוּ", "דִילוּעִין", "אֲבָל", "אִם", "עָשׂוּ", "דִילוּעִין", "כְּיֶרֶק", "הֵן."]

def liable (formed vegetableRule : Bool) := formed && vegetableRule

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jonah-from-bostra» then decide ((words.drop 0).take 3 = ["רִבִּי", "יוֹנָה", "בוֹצְרָיָיא"]) else
  false

theorem textualCase (formed : Bool) :
    (inPassage «rebbi-jonah-from-bostra» = true ∧
     (words.drop 5).take 3 = ["פְּטוּרִין", "מִן", "הַמַּעֲשֵׂר."] ∧
     (words.drop 10).take 4 = ["עַד", "שֶׁלֹּא", "עָשׂוּ", "דִילוּעִין"]) ∧
    ((liable formed true = liable formed false) ↔ formed = false) := by
  refine ⟨by decide, ?_⟩
  cases formed <;> decide

theorem consequence (v : Bool) :
    (inPassage «rebbi-jonah-from-bostra» = true ∧
     (words.drop 14).take 6 = ["אֲבָל", "אִם", "עָשׂוּ", "דִילוּעִין", "כְּיֶרֶק", "הֵן."]) ∧
    (liable true v ≠ liable false v ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BostraGourdTransition
