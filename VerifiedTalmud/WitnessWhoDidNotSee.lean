import VerifiedTalmud.Catalog
/-! 5:5:6. Code guilty as true. Rabbi Yoḥanan says the accused is acquitted. Same coding. Reish Lakish says he is guilty; Rabbi Yoḥanan answers that the deliberation is held only so the verdict should not seem obscure. -/
namespace Talmud.WitnessWhoDidNotSee
open Catalog

def words : List String := ["לֹא", "רָאָה.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "זַכַּאי.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "חַיָיב.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹחָנָן.", "וַהֲלֹא", "זַכַּאי", "הוּא.", "וְלָמָּה", "דָנִין", "אֵילּוּ", "כְנֶגֶד", "אֵילּוּ.", "שֶׁלֹּא", "יֵירָאֶה", "דִין", "זֶה", "יוצֵא", "מְעֻמְעָם."]

abbrev verdict (p : Person) : Bool := if p = «rabbi-yochanan-b-napacha» then false else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 3 = ["רֵישׁ", "לָקִישׁ", "אָמַר."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 4 = ["רִבִּי", "יוֹחָנָן", "אָמַר.", "זַכַּאי."]) ∧
    (verdict «rabbi-yochanan-b-napacha» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 4 = ["רֵישׁ", "לָקִישׁ", "אָמַר.", "חַיָיב."]) ∧
    (verdict «rabbi-shimon-b-lakish» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessWhoDidNotSee
