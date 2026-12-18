import VerifiedTalmud.Catalog
/-! 5:1:1. Keep the four Hebrew gear terms distinct even where the English uses bridle twice. Restrict the domain to the four listed examples. The general rule can cover further animals. This test considers only the gear named in the opening list. -/
namespace Talmud.TheFourExamplesOfAnimalTack
open Catalog

def words : List String := ["משנה:", "בַּמֶּה", "בְּהֵמָה", "יוֹצְאָה", "וּבַמָּה", "אֵינָהּ", "יוֹצְאָה.", "יוֹצֵא", "הַגָּמָל", "בָּאִיפְסָר", "וְהַנָּקָה", "בַחֲטָם", "וְהַלִּיבְדְּקֵס", "בַּפְרוּמְבִּיָּא", "וְהַסּוּס", "בַּשֵׁיר", "וְכָל", "בַּעֲלֵי", "הַשֵּׁיר", "יוֹצְאִין", "בַּשֵּׁיר", "וְנִמְשָׁכִין", "בַּשֵּׁיר", "וּמַזִּין", "עֲלֵיהֶן", "וְטוֹבְלִין", "בִּמְקוֹמָן:"]

inductive Animal1812 where | camel | sheCamel | donkey | horse deriving DecidableEq
inductive Gear1812 where | halter | ring | donkeyBridle | chain deriving DecidableEq
abbrev gear1812 : Animal1812 → Gear1812 | .camel => .halter | .sheCamel => .ring | .donkey => .donkeyBridle | .horse => .chain

theorem textualCase (a b : Animal1812) :
    ((words.drop 7).take 9 = ["יוֹצֵא", "הַגָּמָל", "בָּאִיפְסָר", "וְהַנָּקָה", "בַחֲטָם", "וְהַלִּיבְדְּקֵס", "בַּפְרוּמְבִּיָּא", "וְהַסּוּס", "בַּשֵׁיר"]) ∧
    (gear1812 a = gear1812 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Animal1812) :
    ((words.drop 14).take 9 = ["וְהַסּוּס", "בַּשֵׁיר", "וְכָל", "בַּעֲלֵי", "הַשֵּׁיר", "יוֹצְאִין", "בַּשֵּׁיר", "וְנִמְשָׁכִין", "בַּשֵּׁיר"]) ∧
    (gear1812 a = .chain ↔ a = .horse) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheFourExamplesOfAnimalTack
