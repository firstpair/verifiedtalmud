import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MournerConsistency
open Catalog
set_option autoImplicit false

def consistent (m d f : Prop) := ((m → ¬f) ∧ (¬m → ¬d))

def attribution15 : List String := ["כֹּהֵן", "מַהוּ", "שֶׁיִּטָּמֵא", "לִכְבוֹד", "רַבּוֹ.", "רִבִּי", "יַנַּאִי", "זְעִירָא", "דָּמָךְ", "חָמוֹי.", "הוּא", "הֲוָה", "חָמוֹי", "וְהוּא", "הֲוָה", "רַבֵּיהּ.", "שָׁאַל", "לְרִבִּי", "יוֹסֵי", "וְאָסַר", "לֵיהּ.", "שָׁמַע", "רִבִּי", "אָחָא", "וָמַר", "יִטָּמֵאוּ", "לוֹ", "תַלְמִידָיו.", "רִבִּי", "יוֹסֵי", "נִטְמְאוּ", "לוֹ", "תַלְמִידָיו", "וְאָכְלוּ", "בָשָׂר", "וְשָׁתוּ", "יַיִן.", "אָמַר", "לוֹן", "רִבִּי", "מָנָא", "חָדָא", "מִן", "תַּרְתֵּי", "לָא", "פְלָטַת", "לְכוֹן.", "אִם", "אֲבֵילִים", "אַתֶּם", "לָמָּה", "אֲכַלְתֶּם", "בָּשָׂר", "וְלָמָּה", "שְׁתִיתֶם", "יַיִן.", "וְאִם", "אֵין", "אַתֶּם", "מִתְאַבְּלִין", "לָמָּה", "נִטְמֵאתֶם."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yannai-zeira» then decide ((attribution15.drop 5).take 3 = ["רִבִּי", "יַנַּאִי", "זְעִירָא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution15.drop 16).take 3 = ["שָׁאַל", "לְרִבִּי", "יוֹסֵי"]) else
  if p = «rav-aha» then decide ((attribution15.drop 22).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «mana-berakhot-mourning» then decide ((attribution15.drop 39).take 2 = ["רִבִּי", "מָנָא"]) else
  false

theorem dilemma (m d f : Prop) (x : d) (y : f) : (participant «rabbi-yannai-zeira» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rav-aha» = true ∧
     participant «mana-berakhot-mourning» = true) ∧
    (¬consistent m d f) := by
  refine ⟨by decide, ?_⟩
  unfold consistent at *
  grind

theorem possible (d f : Prop) : (participant «rabbi-yannai-zeira» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rav-aha» = true ∧
     participant «mana-berakhot-mourning» = true) ∧
    ((∃ m : Prop, consistent m d f) ↔ ¬(d ∧ f)) := by
  refine ⟨by decide, ?_⟩
  unfold consistent
  constructor
  · rintro ⟨m, h⟩
    grind
  · intro h
    exact ⟨d, by grind⟩

end Talmud.MournerConsistency
