import VerifiedTalmud.Catalog
/-! 1:2:4. A true flag marks insides kept for eating. Rabbi Yoḥanan reports hearing Rabbi Shimon ben Elazar teach this. The explanation distinguishes eating from sowing. Only that purpose is modeled. -/
namespace Talmud.CucumberAndMelonSeeds
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן", "רְכִיב", "הֲוִינָא", "עַל", "כִּיתְפֵי", "דְסַבִּי", "וְשָׁמְעִית", "קָלֵיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "יְתִיב", "מַתְנֵי.", "מַכְנִיסִין", "בִּמְעֵי", "מֵלַפֶּפּוֹן", "וְאֵין", "מַכְנִיסִין", "בִּמְעֵי", "אֲבַטִּיחַ.", "מָה", "בֵּין", "מֵיעֵי", "מֵלַפֶּפּוֹן", "לִמְעֵי", "אֲבַטִּיחַ.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בַּר", "בַּרְסָנָא", "מֵעֵי", "מֵלַפֶּפּוֹן", "לָאֲכִילָה.", "מְעֵי", "אֲבַטִּיחַ", "לִזְרִיעָה.", "אִם", "אוֹמֵר", "אַתְּ", "כֵּן", "נִמְצֵאתָ", "מְכַבֵּד", "אֶת", "הַקַּרְקַע", "בְּשַׁבָּת."]

abbrev allowed (forEating : Bool) := forEating

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 11).take 3 = ["שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 16).take 7 = ["מַכְנִיסִין", "בִּמְעֵי", "מֵלַפֶּפּוֹן", "וְאֵין", "מַכְנִיסִין", "בִּמְעֵי", "אֲבַטִּיחַ."]) ∧
    (allowed e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 34).take 3 = ["מֵעֵי", "מֵלַפֶּפּוֹן", "לָאֲכִילָה."] ∧
     (words.drop 37).take 3 = ["מְעֵי", "אֲבַטִּיחַ", "לִזְרִיעָה."]) ∧
    (allowed a ≠ allowed b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CucumberAndMelonSeeds
