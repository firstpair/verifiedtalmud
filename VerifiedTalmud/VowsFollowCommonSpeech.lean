import VerifiedTalmud.Catalog
/-! 7:6:3. Rabbi Yoḥanan follows common speech. Rabbi Mana, who raises the question, is not modeled because two sages bear the name. The example shows that usage counts the entrance as the city. -/
namespace Talmud.VowsFollowCommonSpeech
open Catalog

def words : List String := ["רִבִּי", "מָנָא", "בָעֵי.", "לֵית", "הָדָא", "פְלִיגָא", "עַל", "רִבִּי", "יוֹחָנָן.", "דְּרִבִּי", "יוֹחָנָן", "אָמַר.", "הִילְכוּ", "בִנְדָרִים", "אַחַר", "לְשׁוֹן", "בְּנֵי", "אָדָם.", "לֵית", "אוֹרְחֵיהּ", "דְּבַר", "נַשָּׁא", "מֵיחְמֵי", "חַבְרֵיהּ", "בְּפוּמָא", "בָּעֵי", "מֵימַר.", "בְּטִיבֵּרִיָּה", "חַמִּתֵיהּ."]

abbrev included (inCity atEntrance usageCountsEntrance : Bool) := inCity || (atEntrance && usageCountsEntrance)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 3 = ["דְּרִבִּי", "יוֹחָנָן", "אָמַר."]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 6 = ["הִילְכוּ", "בִנְדָרִים", "אַחַר", "לְשׁוֹן", "בְּנֵי", "אָדָם."]) ∧
    (included false true u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 2 = ["בְּטִיבֵּרִיָּה", "חַמִּתֵיהּ."]) ∧
    (included false e true = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.VowsFollowCommonSpeech
