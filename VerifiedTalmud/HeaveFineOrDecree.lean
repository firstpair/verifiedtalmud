import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:1:11. Rabbi Yohanan’s penalty reading and Rav’s decree reading differ for a condition arising through another person or spontaneously.
MODEL: In this part of the heave discussion a marks action by another and s spontaneous origin. Hold the condition fixed and otherwise assume personal agency.
-/
namespace Talmud.HeaveFineOrDecree
open Catalog

def test (v : Person) (a s : Prop) := (v=«rabbi-yochanan-b-napacha» ∧ ¬a ∧ ¬s) ∨ v=«rav»

def attribution11 : List String := ["הַמָּשׁוּךְ", "וְהַנּוֹלָד", "מָהוּל", "וְהַמָּל", "עַד", "שֶׁלֹּא", "נִתְגַּיֵיר", "לֹא", "יֹאכְלוּ", "בַתְּרוּמָה.", "רִבִּי", "זְרִיקָן", "רִבִּי", "יַנַּאי", "בֵּירִבִּי", "יִשְׁמָעֵאל", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן.", "מִשּׁוּם", "קְנָס.", "רִבִּי", "יִרְמְיָה", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "בְּשֵׁם", "רַב.", "גְּזֵירָה", "גָּזְרוּ.", "מַה", "נְפַק", "מִן", "בֵּינֵיהוֹן.", "מָשַׁךְ", "לוֹ", "אַחֵר", "עָרְלָה", "אוֹ", "שֶׁנִּמְשְׁכָה", "מֵאֵילֶיהָ.", "אִין", "תֵּימַר", "קְנָס.", "אֵין", "כָּאן", "קְנָס.", "אִין", "תֵּימַר", "גְּזֵירָה", "גָּזְרוּ.", "אֲפִילוּ", "כֵן", "גְּזֵירָה", "גָּזְרוּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-zerika» then decide ((attribution11.drop 10).take 2 = ["רִבִּי", "זְרִיקָן"]) else
  if p = «rabbi-yannai-b-yishmael» then decide ((attribution11.drop 12).take 4 = ["רִבִּי", "יַנַּאי", "בֵּירִבִּי", "יִשְׁמָעֵאל"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution11.drop 21).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution11.drop 23).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק"]) else
  false

theorem criterion (a s : Prop) :
    (participant «rabbi-zerika» = true ∧
     participant «rabbi-yannai-b-yishmael» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true) ∧
    (test «rav» a s ∧ ¬test «rabbi-yochanan-b-napacha» a s ↔ a ∨ s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rav»] at * <;> grind

theorem boundary (s : Prop) :
    (participant «rabbi-zerika» = true ∧
     participant «rabbi-yannai-b-yishmael» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true) ∧
    ((test «rabbi-yochanan-b-napacha» False s ↔ test «rabbi-yochanan-b-napacha» True s) ↔ s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rav»] at * <;> grind

end Talmud.HeaveFineOrDecree
