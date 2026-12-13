import VerifiedTalmud.Catalog
/-! 5:1:6. In the counterproposal a penalty suffices to give the gleanings to the poor under either view. Without that ground the competing accounts no longer predict the same award. If the poor receive the produce but must first tithe it, the penalty rather than exemption explains the result in this two-ground comparison. -/
namespace Talmud.GleaningsBeneathTheStack
open Catalog

def words : List String := ["וַיי", "דָא", "אֲמַר", "דָּא", "גָּדִישׁ", "שֶׁלֹּא", "לוּקָט", "תַּחְתָּיו.", "רִבִי", "מָנָא", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "דְּבֵית", "שַׁמַּאי.", "אָמַר", "לֵיהּ", "רִבִּי", "יָסָא", "שָׁמַעְנוּ", "שֶׁהוּא", "פָּטוּר", "מִמַּעַשְׂרוֹת.", "דִבְרֵי", "הַכֹּל", "הִיא", "מִשּׁוּם", "קְנָס.", "וּכְבֵית", "הִלֵּל", "עֲנִיִים", "מְעַשְּׂרִים", "וְאוֹכְלִין."]

def givePoor (shammai fine : Bool) := shammai || fine
def untithed (shammai : Bool) := shammai

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 8).take 2 = ["רִבִי", "מָנָא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 9 = ["רִבִי", "מָנָא", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "דְּבֵית", "שַׁמַּאי."] ∧
     (words.drop 25).take 5 = ["דִבְרֵי", "הַכֹּל", "הִיא", "מִשּׁוּם", "קְנָס."]) ∧
    (givePoor true f = givePoor false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s f : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 21).take 4 = ["שָׁמַעְנוּ", "שֶׁהוּא", "פָּטוּר", "מִמַּעַשְׂרוֹת."] ∧
     (words.drop 30).take 5 = ["וּכְבֵית", "הִלֵּל", "עֲנִיִים", "מְעַשְּׂרִים", "וְאוֹכְלִין."]) ∧
    ((givePoor s f = true ∧ untithed s = false) ↔ s = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.GleaningsBeneathTheStack
