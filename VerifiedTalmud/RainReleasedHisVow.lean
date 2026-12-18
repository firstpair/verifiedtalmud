import VerifiedTalmud.Catalog
/-! 3:9:5. Rain began to drip. To release this man’s vow. -/
namespace Talmud.RainReleasedHisVow
open Catalog

def words : List String := ["הִתְחִילוּ", "גְּשָׁמִים", "מְנַטְּפִין.", "אָמְרוּ.", "לָא", "בָאוּ", "אֵילּוּ", "אֶלָּא", "לְהַתִּיר", "נִדְרוֹ", "שֶׁלָּזֶה."]

abbrev released2826 (rain : Bool) : Bool := rain

theorem textualCase  :
    ((words.drop 0).take 3 = ["הִתְחִילוּ", "גְּשָׁמִים", "מְנַטְּפִין."]) ∧
    (released2826 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 7 = ["לָא", "בָאוּ", "אֵילּוּ", "אֶלָּא", "לְהַתִּיר", "נִדְרוֹ", "שֶׁלָּזֶה."]) ∧
    (released2826 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RainReleasedHisVow
