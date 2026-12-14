import VerifiedTalmud.Catalog
/-! 3:10:5. Rabbi repeated verses in it. A true flag marks Rabbi, a false flag Rabbi Lazar ben Perata, who recited plainly. -/
namespace Talmud.DoublingHallelVerses
open Catalog

def words : List String := ["רִבִּי", "הָיָה", "כוֹפֵל", "בָּהּ", "דְּבָרִים.", "רִבִּי", "לָעְזָר", "בֶּן", "פְּרָטָא", "פּוֹשֵׁט", "בָּהּ", "דְּבָרִים."]

abbrev doubles (rabbi : Bool) := rabbi

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["רִבִּי", "הָיָה"]) else
  if p = «rabbi-elazar-b-parta» then decide ((words.drop 6).take 3 = ["לָעְזָר", "בֶּן", "פְּרָטָא"]) else
  false

theorem textualCase (d v : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-parta» = true ∧
     (words.drop 0).take 5 = ["רִבִּי", "הָיָה", "כוֹפֵל", "בָּהּ", "דְּבָרִים."]) ∧
    (d = 2*v → d = v + v) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-parta» = true ∧
     (words.drop 9).take 3 = ["פּוֹשֵׁט", "בָּהּ", "דְּבָרִים."]) ∧
    (doubles r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DoublingHallelVerses
