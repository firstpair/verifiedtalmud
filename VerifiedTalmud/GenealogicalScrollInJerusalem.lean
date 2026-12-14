import VerifiedTalmud.Catalog
/-! 4:15:1. The first flag says the scroll calls the man a bastard; the second that he was born of a married woman. Both are written there. The first flag says the union is punishable by court execution; the second that it carries only extirpation. Taking Rebbi Joshua’s view from the preceding mishna, only the former produces a bastard, and adultery is such a union. -/
namespace Talmud.GenealogicalScrollInJerusalem
open Catalog

def words : List String := ["משנה:", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "עַזַּאי", "מָצָאתִי", "מְגִילַּת", "יוֹחֲסִין", "בִּירוּשָׁלֵם", "וְכָתוּב", "בָּהּ", "אִישׁ", "פְּלוֹנִי", "מַמְזֵר", "מֵאֵשֶׁת", "אִישׁ", "לְקַיֵים", "דִּבְרֵי", "רִבִּי", "יְהוֹשֻׁעַ."]

abbrev supports (scrollSaysBastard fromMarriedWoman : Bool) : Bool := scrollSaysBastard && fromMarriedWoman
abbrev bastardOnJoshua (courtDeathUnion karetOnly : Bool) : Bool := courtDeathUnion

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 1).take 5 = ["אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "עַזַּאי"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 18).take 3 = ["דִּבְרֵי", "רִבִּי", "יְהוֹשֻׁעַ."]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 12).take 5 = ["אִישׁ", "פְּלוֹנִי", "מַמְזֵר", "מֵאֵשֶׁת", "אִישׁ"]) ∧
    (supports true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (k : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 17).take 4 = ["לְקַיֵים", "דִּבְרֵי", "רִבִּי", "יְהוֹשֻׁעַ."]) ∧
    (bastardOnJoshua true k = true ∧ bastardOnJoshua false true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.GenealogicalScrollInJerusalem
