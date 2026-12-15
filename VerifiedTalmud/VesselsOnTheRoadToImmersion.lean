import VerifiedTalmud.Catalog
/-! 8:1:5. The Sages did not decree impurity on vessels found in Jerusalem; the first flag marks Jerusalem. Being on the road down to immersion shows they were going to be immersed; either reason suffices, and without both they are not presumed pure. -/
namespace Talmud.VesselsOnTheRoadToImmersion
open Catalog

def words : List String := ["לֹא", "כֵן", "אָמַר", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "לֹא", "גָזְרוּ", "עַל", "הַכֵּלִים", "שֶׁבִּירוּשָׁלִַם.", "מִכֵּיוָן", "שֶׁנִּמְצְאוּ", "דֶּרֶךְ", "יְרִידָה", "לְבֵית", "טְבִילָה", "נַעֲשׂוּ", "הוֹכִיחַ."]

abbrev presumedPure (inJerusalem onDescent : Bool) : Bool := inJerusalem || onDescent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 3).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 5 = ["לֹא", "גָזְרוּ", "עַל", "הַכֵּלִים", "שֶׁבִּירוּשָׁלִַם."]) ∧
    (presumedPure true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 6 = ["מִכֵּיוָן", "שֶׁנִּמְצְאוּ", "דֶּרֶךְ", "יְרִידָה", "לְבֵית", "טְבִילָה"]) ∧
    (presumedPure j true = true ∧ presumedPure false false = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.VesselsOnTheRoadToImmersion
