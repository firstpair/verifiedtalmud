import VerifiedTalmud.Catalog
/-! 3:1:2–4. Restrict the general statement about water to the next two mixtures. The passage does not select a numbered Mana identity. Distinguish crumbs of dough from barley flour even though both mixtures involve water. -/
namespace Talmud.WaterAndTheFirstTwoMixtures
open Catalog

def paragraph2 : List String := ["הלכה:", "וָאֵילּוּ", "עוֹבְרִין", "בַּפֶּסַח", "כול׳.", "אָמַר", "רִבִּי", "מְנָא.", "וְכוּלְּהוֹן", "עַל", "יְדֵי", "מוֹיי."]
def paragraph3 : List String := ["כּוּתָּח", "הַבַּבְלִי.", "דּוּ", "יְהִיב", "בֵּיהּ", "מַלְמוֹלִין", "דְּלִישׁ."]
def paragraph4 : List String := ["שֵׁכָר", "הַמָּדִי.", "דּוּ", "יְהִיב", "בֵּיהּ", "קֶמַח", "דִּשְׂעָרִין."]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
inductive Mixture where | kutah | beer deriving DecidableEq
abbrev ingredient : Mixture → String | .kutah => "מלמולין דליש" | .beer => "קמח דשערין"
abbrev sharesWater (usesWater : Mixture → Prop) := ∀ m, usesWater m

theorem textualCase (water : Mixture → Prop) (h : sharesWater water) :
    ((words.drop 5).take 7 = ["אָמַר", "רִבִּי", "מְנָא.", "וְכוּלְּהוֹן", "עַל", "יְדֵי", "מוֹיי."]) ∧
    (water .kutah ∧ water .beer) := by
  refine ⟨by decide, ?_⟩
  exact ⟨h _, h _⟩

theorem consequence (a b : Mixture) :
    ((words.drop 12).take 7 = ["כּוּתָּח", "הַבַּבְלִי.", "דּוּ", "יְהִיב", "בֵּיהּ", "מַלְמוֹלִין", "דְּלִישׁ."] ∧
     (words.drop 19).take 7 = ["שֵׁכָר", "הַמָּדִי.", "דּוּ", "יְהִיב", "בֵּיהּ", "קֶמַח", "דִּשְׂעָרִין."]) ∧
    (ingredient a = ingredient b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WaterAndTheFirstTwoMixtures
