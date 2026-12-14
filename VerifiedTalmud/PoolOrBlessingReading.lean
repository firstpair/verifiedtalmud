import VerifiedTalmud.Catalog
/-! 1:3:6. Record the attribution in this line. Rabbi Mana’s comment follows, and he is not modeled because the catalog has two sages of that name. The two spellings are set side by side first. The chain recorded ends with him. -/
namespace Talmud.PoolOrBlessingReading
open Catalog

def words : List String := ["אִילָן", "שֶׁנֶּעֱקַר", "וּבוֹ", "בְּרֵיכָה", "וּבוֹ", "בְרָכָה.", "רִבִּי", "חוּנָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "וּבוֹ", "בְּרִיכָה.", "אָמַר", "רִבִּי", "מָנָא", "אִית", "בְּנֵי", "נָשׁ", "שְׁמוֹן", "בְּרִיכָה", "כְּמָאן", "דְּאָמַר", "בּוֹא", "בְּרוּךְ", "יי."]

abbrev source (p : Person) : Option Person := if p = «rebbi-huna» then some «rabbi-yochanan-b-napacha» else none

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 7).take 1 = ["חוּנָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["יוֹחָנָן"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 7 = ["רִבִּי", "חוּנָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "וּבוֹ", "בְּרִיכָה."]) ∧
    (source «rebbi-huna» = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["אִילָן", "שֶׁנֶּעֱקַר", "וּבוֹ", "בְּרֵיכָה", "וּבוֹ", "בְרָכָה."]) ∧
    (source «rabbi-yochanan-b-napacha» = none ∧ source «rebbi-huna» ≠ source «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PoolOrBlessingReading
