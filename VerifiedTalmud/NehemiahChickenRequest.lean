import VerifiedTalmud.Catalog
/-! 8:8:11. The flags record giving a chicken and giving its price. He gave the price and sent the man to buy meat. The lament is Neḥemiah’s own judgment of the outcome. -/
namespace Talmud.NehemiahChickenRequest
open Catalog

def words : List String := ["נְחֶמְיָה", "אִישׁ", "שִׁיחִין", "פְּגַע", "בֵּיהּ", "יְרוּשַׁלְמִי", "אֶחָד", "אֲמַר", "לֵיהּ", "זְכִי", "עִימִּי", "חָדָא", "תַּרְנְגוֹלְתָא.", "אֲמַר", "לֵיהּ", "הֵי", "לָךְ", "טִימִיתֵיהּ", "וְזִיל", "זְבוֹן", "קוּפָּד", "וְאָכַל", "וָמִית.", "וְאָמַר", "בּוֹאוּ", "וְסִפְדּוּ", "לַהֲרוּגוֹ", "שֶׁל", "נְחֶמְיָה."]

abbrev requestMet (chicken _money : Bool) := chicken

def inPassage (p : Person) : Bool :=
  if p = «nehemiah-the-ditch-digger» then decide ((words.drop 0).take 3 = ["נְחֶמְיָה", "אִישׁ", "שִׁיחִין"]) else
  false

theorem textualCase (c m : Bool) :
    (inPassage «nehemiah-the-ditch-digger» = true ∧
     (words.drop 9).take 4 = ["זְכִי", "עִימִּי", "חָדָא", "תַּרְנְגוֹלְתָא."]) ∧
    (requestMet c m = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

theorem consequence  :
    (inPassage «nehemiah-the-ditch-digger» = true ∧
     (words.drop 15).take 6 = ["הֵי", "לָךְ", "טִימִיתֵיהּ", "וְזִיל", "זְבוֹן", "קוּפָּד"] ∧
     (words.drop 24).take 5 = ["בּוֹאוּ", "וְסִפְדּוּ", "לַהֲרוּגוֹ", "שֶׁל", "נְחֶמְיָה."]) ∧
    (requestMet false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NehemiahChickenRequest
