import VerifiedTalmud.Catalog
/-! 4:2:10. The first flag marks the merit just told, the second his detour to greet Rebbi Simeon ben Ḥalfuta. He did not know whether it was the first. The flags are as above. Or the detour on the road from Tiberias to Sepphoris to greet Rebbi Simeon ben Ḥalfuta; either would suffice, neither alone is known. Rebbi Ḥanina is taken to be Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.LongLifeForAGreeting
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "חֲנִינָה.", "זָכִית", "מַאַרְכָה", "יוֹמִין.", "אִין", "בְּגִין", "הָדָא", "מִילְּתָא", "לֵית", "אֲנָא", "יְדַע.", "אִין", "בְּגִין", "דַּהֲוִית", "סְלִיק", "מִן", "טִיבֵּרִיָּא", "לְצִיפּוֹרִין.", "[וַהֲוִינָא]", "עֲקִים", "אִיסִרָטִין", "מֵּיעוֹל", "מִישְׁאוֹל", "בִּשְׁלָמֵיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "חַלְפוּתָא", "בְּעֵין", "תִּינָה", "לֵית", "אֲנָא", "יְדַע."]

abbrev longLife (thisMerit greeting : Bool) := thisMerit || greeting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "חֲנִינָה."]) else
  if p = «shimon-b-chalafta» then decide ((words.drop 26).take 4 = ["דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "חַלְפוּתָא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «shimon-b-chalafta» = true ∧
     (words.drop 3).take 10 = ["זָכִית", "מַאַרְכָה", "יוֹמִין.", "אִין", "בְּגִין", "הָדָא", "מִילְּתָא", "לֵית", "אֲנָא", "יְדַע."]) ∧
    (longLife true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «shimon-b-chalafta» = true ∧
     (words.drop 24).take 6 = ["מִישְׁאוֹל", "בִּשְׁלָמֵיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "חַלְפוּתָא"]) ∧
    (longLife false true = true ∧ longLife false false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.LongLifeForAGreeting
