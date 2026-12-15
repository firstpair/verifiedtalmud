import VerifiedTalmud.Catalog
/-! 10:6:2. The first flag marks pickled food, the second food cooked in water. He reads “cooked in water”. The flags are as before. Pickled is like hot already, so the case teaches nothing new. -/
namespace Talmud.PickledIsLikeHot
open Catalog

def words : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹחָנָן", "לֵית", "כָּאן", "נִכְבָּשִּׁין", "אֶלָּא", "נִשְׁלָקִין.", "כָּבוּשׁ", "[כְּרוֹתֵחַ]", "הוּא."]

abbrev absorbsLikeHot (pickled cookedInWater : Bool) : Bool := pickled || cookedInWater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 4 = ["לֵית", "כָּאן", "נִכְבָּשִּׁין", "אֶלָּא"]) ∧
    (absorbsLikeHot false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 2 = ["כָּבוּשׁ", "[כְּרוֹתֵחַ]"]) ∧
    (absorbsLikeHot true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PickledIsLikeHot
