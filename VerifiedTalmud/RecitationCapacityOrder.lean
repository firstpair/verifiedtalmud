import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 12:6:4. Samuel bar Isaac distinguishes capacity from actual recitation. Mana adds an order requirement if recitation is undertaken.
MODEL: Track compliance with both instructions without declaring every procedural fault invalidating.
-/
namespace Talmud.RecitationCapacityOrder
open Catalog

def test (v : Person) (capable recites ordered : Prop) := v=«rabbi-shmuel-b-yitzhak» ∧ capable ∧ (recites → ordered)

def attribution4 : List String := ["וְקִרְיָיה", "מְעַכֶּבֶת.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "הָרָאוּי", "לְקִרְיָיה", "אֵין", "קִרְיָיה", "מְעַכֶּבֶת", "וְשֶׁאֵינוֹ", "רָאוּי", "לְקִרְיָיה", "קִרְיָיה", "מְעַכֶּבֶת.", "אָמַר", "רִבִּי", "מָנָא.", "אַף", "עַל", "גַּב", "דְּרִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "אָמַר.", "אֵין", "קִרְיָיה", "מְעַכֶּבֶת.", "מוֹדֶה", "שֶׁאִם", "בָּא", "לְאוֹמְרָן", "שֶׁהוּא", "אוֹמֵר", "עַל", "הַסֵּדֶר.", "וּבִלְחוּד", "דְּלָא", "תֵימַר.", "מֵאֵן", "יְבָמִי", "לְהָקִים", "לֹא", "אָבָה", "יַבְּמִי", "לֹא", "חָפַצְתִּי", "לְקַחְתָּהּ.", "אֶלָּא", "מֵאֵן", "יְבָמִי", "לְהָקִים", "לְאָחִיו", "שֵׁם", "בְּיִשְׂרָאֵל", "לֹא", "אָבָה", "יַבְּמִי", "לֹא", "חָפַצְתִּי", "לְקַחְתָּהּ."]

def participant (p : Person) : Bool :=
  if p = «mana-recitation-order» then decide ((attribution4.drop 19).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem criterion (c o : Prop) :
    (participant «mana-recitation-order» = true) ∧
    (test «rabbi-shmuel-b-yitzhak» c False o ∧ ¬test «rabbi-shmuel-b-yitzhak» c True o ↔ c ∧ ¬o) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (r o : Prop) :
    (participant «mana-recitation-order» = true) ∧
    (¬test «rabbi-shmuel-b-yitzhak» False r o ∧ test «rabbi-shmuel-b-yitzhak» True r o ↔ ¬r ∨ o) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.RecitationCapacityOrder
