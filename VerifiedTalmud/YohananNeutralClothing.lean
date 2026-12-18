import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 12:3:4. Rabbi Yohanan asks for neither white nor black to avoid shame under either outcome.
MODEL: Reconstruct the reasoning with the two extreme colors risky in opposite outcomes. This is a model of his precaution, not a general symbolism.
-/
namespace Talmud.YohananNeutralClothing
open Catalog

def test (v : Person) (a b j : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((j → ¬b) ∧ (¬j → ¬a))

def attribution4 : List String := ["רִבִּי", "יוֹחָנָן", "מְפַקֵּד.", "אַלְבְּשׁוּנִי", "בּוֹרְדִּיקָא", "לָא", "חִיוְרִין", "וְלָא", "אוּכְמִין.", "אִין", "קָמִית", "בֵּינֵי", "צַדִּיקַיַא", "לָא", "נִבְהָת.", "וְאִין", "קָמִית", "בֵּינֵי", "רְשִׁיעַיָיא", "לָא", "נִבְהִית.", "רִבִּי", "יֹאשַׁיָּא", "פְּקִיד.", "אַלְבְּשׁוּנִי", "חִיוְורִין", "חֲפוּתִין.", "אָמְרוּ", "לֵיהּ.", "מַה", "אַתְּ", "טָב", "מִן", "רַבָּךְ.", "אָמַר", "לוֹן.", "וּמַה", "אֲנָא", "בְהִית", "בְּעוֹבְדַּיי.", "רִבִּי", "יִרְמְיָה", "מְפַקֵּד.", "אַלְבְּשׁוּנִי", "חִיוְרִין", "חֲפוּתִין.", "אַלְבְּשׁוּנִי", "דִּנְרָסַיי.", "וֶהָבוּן", "מְסָנַאיי", "בְּרַגְלַיי", "וְחוּטְרָא", "בְיָדַי", "וִיהֲבוּנִי", "עַל", "סִיטְרָא.", "אִין", "אֲתִי", "מְשִׁיחָא", "וַאֲנָא", "מָעֲתָד."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((attribution4.drop 21).take 2 = ["רִבִּי", "יֹאשַׁיָּא"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution4.drop 40).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  false

theorem criterion (a b : Prop) :
    (participant «rabbi-yoshiah» = true ∧
     participant «rabbi-yirmeyah» = true) ∧
    (test «rabbi-yochanan-b-napacha» a b True ∧ test «rabbi-yochanan-b-napacha» a b False ↔ ¬a ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a b j : Prop) (q : test «rabbi-yochanan-b-napacha» a b j) :
    (participant «rabbi-yoshiah» = true ∧
     participant «rabbi-yirmeyah» = true) ∧
    (¬test «rabbi-yochanan-b-napacha» a b (¬j) ↔ a ∨ b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.YohananNeutralClothing
