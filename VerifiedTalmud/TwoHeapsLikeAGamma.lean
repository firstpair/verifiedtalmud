import VerifiedTalmud.Catalog
/-! 6:4:2–3. The number counts the sheaves or heaps, the flag that they are at the end of the harvest. The Mishnah allows two and not three; Rebbi Joḥanan sets the two in the shape of a Gamma. The catalog spells the name חייה; the text writes חייא. Heaps mark the end of the harvest, single olives do not, so two olives lying loose do not qualify as forgotten even though two heaps do. -/
namespace Talmud.TwoHeapsLikeAGamma
open Catalog

def paragraph2 : List String := ["הלכה:", "רִבִּי", "בּוּן", "בַּר", "חִיָיא", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "עֲשָׂאָן", "כְּמִין", "גַּם."]
def paragraph3 : List String := ["לֹא", "אָמַר", "אֶלָּא", "צִיבּוּרִין", "הָא", "זֵיתִים", "לֹא.", "מַה", "בֵּין", "הַצִּיבּוּרִין", "מַה", "בֵּין", "הַזֵּתִים.", "צִיבּוּרִין", "גְּמַר", "מְלָאכָה.", "זֵיתִים", "אֵינָן", "גְּמַר", "מְלָאכָה."]

def words : List String := paragraph2 ++ paragraph3
abbrev forgottenQualifies (count : Nat) (endOfHarvest : Bool) : Bool := endOfHarvest && decide (count ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 1).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["בְּשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 3 = ["עֲשָׂאָן", "כְּמִין", "גַּם."]) ∧
    (forgottenQualifies 2 true = true ∧ forgottenQualifies 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 7 = ["צִיבּוּרִין", "גְּמַר", "מְלָאכָה.", "זֵיתִים", "אֵינָן", "גְּמַר", "מְלָאכָה."]) ∧
    (forgottenQualifies 2 false = false ∧ forgottenQualifies 2 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoHeapsLikeAGamma
