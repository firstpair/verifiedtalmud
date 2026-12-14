import VerifiedTalmud.Catalog
/-! 5:4:6. The flags record a request for a fowl and a gift of money instead. Nehemiah of Shiḥin gave the price of a fowl and told the man to buy meat. The story ends with his self-reproach. -/
namespace Talmud.NehemiahAndTheBeggar
open Catalog

def words : List String := ["נְחֶמְיָה", "אִישׁ", "שִׁיחִין", "פָּגַע", "בּוֹ", "יְרוּשׁלְמִי", "אֶחָד.", "אֲמַר", "לֵיהּ.", "זְכֵה", "עִימִּי", "חָדָא", "תַּרְנוּגְלָא.", "אֲמַר", "לֵיהּ.", "הֵא", "לָךְ", "טִימִיתֵהּ", "קוּפָּד.", "וּזְבַן", "קוּפָּד", "וְאָכַל", "וָמִית.", "וַהֲוָה", "צְוַוח", "וְאָמַר.", "בּוֹאוּ", "וְסִפְדּוּ", "לָהֲרוּגוֹ", "שֶׁלְנְחֶמְיָה."]

abbrev fulfilled (askedFowl gaveMoney : Bool) := askedFowl && !gaveMoney

def inPassage (p : Person) : Bool :=
  if p = «nehemiah-the-ditch-digger» then decide ((words.drop 0).take 3 = ["נְחֶמְיָה", "אִישׁ", "שִׁיחִין"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «nehemiah-the-ditch-digger» = true ∧
     (words.drop 9).take 4 = ["זְכֵה", "עִימִּי", "חָדָא", "תַּרְנוּגְלָא."]) ∧
    (fulfilled true m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r : Bool) :
    (inPassage «nehemiah-the-ditch-digger» = true ∧
     (words.drop 15).take 4 = ["הֵא", "לָךְ", "טִימִיתֵהּ", "קוּפָּד."]) ∧
    (fulfilled r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.NehemiahAndTheBeggar
