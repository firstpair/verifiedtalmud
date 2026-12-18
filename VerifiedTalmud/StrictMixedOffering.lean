import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 8:2:10. Rabbi Shimon applies the stricter consumption rules to each of two offerings whose identities are lost.
MODEL: Represent their admissible times by half-open intervals with common start. This tests the restrictive policy without deciding the objection about causing invalidation.
-/
namespace Talmud.StrictMixedOffering
open Catalog

def test (v : Person) (a b x y : Nat) := v=«shimon-bar-yochai» ∧ (x<a ∧ x<b ∧ y<a ∧ y<b)

def attribution10 : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "זוֹ", "דִּבְרֵי", "בֶּן", "זוֹמָא.", "אֲבָל", "דִּבְרֵי", "חֲכָמִים.", "לְעוֹלָם", "הוּא", "בַחֲלִיטוֹ", "עַד", "שֶׁיָּנִיף", "הָאָשָׁם.", "רִבִּי", "יִרְמְיָה", "בָּעֵי.", "שֶׁיָּנִיף", "האדם", "יְהֵא", "זֶה", "בַחֲלִיטוֹ.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹסֵי.", "לָמָּה", "לֹא.", "מָצִינוּ", "כַּמָּה", "אֲשָׁמוֹת", "דּוֹחִין", "מִפְּנֵי", "סְפֵיקוֹת.", "דְּתַנִּינָן", "תַּמָּן.", "אָשָׁם", "שֶׁנִּתְעָרֵב", "בִּשְׁלָמִים.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "שְׁנֵיהֶם", "יִשָּׁחֵטוּ", "בַצָּפוֹן", "וְיֵאָכְלוּ", "כַּחוֹמֶר", "שֶׁבָּהֶן.", "אָמְרוּ", "לוֹ.", "אֵין", "מֵבִיאִין", "קֳדָשִׁים", "לְבֵית", "הַפְּסוּל."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution10.drop 1).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «shimon-b-zoma» then decide ((attribution10.drop 5).take 2 = ["בֶּן", "זוֹמָא."]) else
  if p = «rabbi-yirmeyah» then decide ((attribution10.drop 16).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution10.drop 26).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem criterion (a b x y : Nat) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «shimon-b-zoma» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (test «shimon-bar-yochai» a b x y ↔ max x y < min a b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a b x : Nat) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «shimon-b-zoma» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (test «shimon-bar-yochai» b b x x ∧ ¬test «shimon-bar-yochai» a b x x ↔ a≤x ∧ x<b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.StrictMixedOffering
