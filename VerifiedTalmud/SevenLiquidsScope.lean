import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 2:1:12. Jonah reads Yehoshua ben Levi’s seven-fluid statement as concerning challah and therefore also impurity.
MODEL: Compare Jonah’s reading to the proposed impurity-only interpretation. Test scope of the statement rather than status of a specific dough.
-/
namespace Talmud.SevenLiquidsScope
open Catalog

def test (v : Person) (reader : Person) (narrow challah impurity : Prop) := v=«rabbi-yehoshua-b-levi» ∧ reader=«rabbi-yonah» ∧ impurity ∧ (challah ↔ ¬narrow)

def attribution12 : List String := ["רִבִּי", "בָּא", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אֵין", "לָךְ", "מְחוּוָר", "אֶלָּא", "שִׁבְעַת", "הַמַּשְׁקִין", "בִּלְבַד.", "רִבִּי", "יוֹסֵי", "בָּעֵי", "מָה", "אִיתְאֲמָרַת", "לַחַלָּה", "לְטוּמְאָה.", "אִין", "תֵּימַר", "לַחַלָּה", "כָּל", "שֶׁכֵּן", "לְטוּמְאָה.", "אִין", "תֵּימַר", "לְטוּמְאָה", "הָא", "לַחַלָּה", "לֹא.", "רִבִּי", "יוֹנָה", "פְּשִׁיטָא", "לֵיהּ", "לַחַלָּה", "כָּל", "שֶׁכֵּן", "לְטוּמְאָה.", "רִבִּי", "יוֹנָה", "כְדַעְתֵּיהּ", "דְּרִבִּי", "יוֹנָה", "תַּנֵּי", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "תַּנֵּי", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי", "דְּתַנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי", "רִבִּי", "טַרְפוֹן", "אוֹמֵר", "נֶאֱמַר", "כָּאן", "חַלָּה.", "וְנֶאֱמַר", "לְהַלָּן", "חַלַּת", "לֶחֶם", "שֶׁמֶן.", "מָה", "חַלָּה", "שֶׁנֶּאֶמְרָה", "לְהַלָּן", "עֲשׂוּיָה", "בְשֶׁמֶן.", "אַף", "חַלָּה", "שֶׁנֶּאֱמַר", "כָּאן", "עֲשׂוּיָה", "בְשֶׁמֶן.", "וְשֶׁמֶן", "אֶחָד", "מִשִּׁבְעַת", "הַמַּשְׁקִין", "הוּא."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution12.drop 0).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rabbi-chiyya» then decide ((attribution12.drop 2).take 2 = ["רִבִּי", "חִיָיה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution12.drop 16).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «shimon-bar-yochai» then decide ((attribution12.drop 62).take 5 = ["דְּתַנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי"]) else
  if p = «rabbi-tarfon» then decide ((attribution12.drop 67).take 2 = ["רִבִּי", "טַרְפוֹן"]) else
  false

theorem criterion (c i : Prop) :
    (participant «rabbi-abba» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-tarfon» = true) ∧
    ((∃ n : Prop, test «rabbi-yehoshua-b-levi» «rabbi-yonah» n c i) ↔ i) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨n,h⟩
    exact h.2.2.1
  · intro h
    exact ⟨¬c,by simp [test,h]⟩

theorem boundary (n c i : Prop) (_h : test «rabbi-yehoshua-b-levi» «rabbi-yonah» n c i) :
    (participant «rabbi-abba» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-tarfon» = true) ∧
    ((i ∧ ¬c ↔ n) ∧ (c → i)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehoshua-b-levi»,«rabbi-yonah»] at * <;> grind

end Talmud.SevenLiquidsScope
