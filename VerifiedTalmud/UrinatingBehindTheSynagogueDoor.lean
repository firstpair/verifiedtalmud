import VerifiedTalmud.Catalog
/-! 2:1:3. The flag marks a wall standing on solid rock, which liquid cannot damage. There, passing water beside the wall is permitted. The first flag marks solid rock, the second that he was in pain and could not hold it. Either one explains his act, so it does not show that the rock was the reason. -/
namespace Talmud.UrinatingBehindTheSynagogueDoor
open Catalog

def words : List String := ["תַּנֵּי.", "בְּצוֹנָם", "מוּתָּר.", "וְהֵיךְ", "אָמְרִין.", "רִבִּי", "יוֹחָנָן", "נְפַק", "מִכְּנִישְׁתָּא", "וְשָׁפַךְ", "מַיִם", "לוֹחֲרֵי", "תַּרְעָא.", "וְלָא", "יָדְעִין", "אִי", "מִשּׁוּם", "דַּהֲוָה", "צוֹנָם", "וְאִין", "מִשּׁוּם", "דַּהֲוָה", "בֵיהּ", "צַעַר", "וְלָא", "הֲוָה", "יְכִיל", "מְסוּבָּר."]

abbrev permittedByWall (solidRock : Bool) : Bool := solidRock
abbrev explains (solidRock inPain : Bool) : Bool := solidRock || inPain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 2 = ["בְּצוֹנָם", "מוּתָּר."]) ∧
    (permittedByWall true = true ∧ permittedByWall false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 11 = ["וְלָא", "יָדְעִין", "אִי", "מִשּׁוּם", "דַּהֲוָה", "צוֹנָם", "וְאִין", "מִשּׁוּם", "דַּהֲוָה", "בֵיהּ", "צַעַר"]) ∧
    (explains true p = true ∧ explains r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

end Talmud.UrinatingBehindTheSynagogueDoor
