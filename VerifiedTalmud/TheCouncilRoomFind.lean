import VerifiedTalmud.Catalog
/-! 7:2:9. A sausage was found in the council meeting room and the matter was brought to Jeremiah. The final step calls on the butchers to recognize their product. The paragraph supplies no identification result. -/
namespace Talmud.TheCouncilRoomFind
open Catalog

def words : List String := ["נוּקְנִיקָה", "אִישְׁתַּכַּח", "בִּכְנִישְׁתָּא", "דְבוּלֵי.", "אֲתַא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יִרְמְיָה.", "אָמַר.", "יַחְכְּמוֹן", "סִיקִיָירִיָּא", "עֲבִידְתֵּהוֹן."]

inductive Stage where | found | referred | askButchers deriving DecidableEq
abbrev inquiry := [Stage.found,.referred,.askButchers]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 7).take 2 = ["רִבִּי", "יִרְמְיָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 4 = ["נוּקְנִיקָה", "אִישְׁתַּכַּח", "בִּכְנִישְׁתָּא", "דְבוּלֵי."] ∧
     (words.drop 4).take 5 = ["אֲתַא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יִרְמְיָה."]) ∧
    (inquiry.take 2 = [.found,.referred]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 10).take 3 = ["יַחְכְּמוֹן", "סִיקִיָירִיָּא", "עֲבִידְתֵּהוֹן."]) ∧
    (inquiry.drop 2 = [.askButchers] ∧ inquiry.getLast? = some .askButchers) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheCouncilRoomFind
