import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StudyAbroad
open Catalog
set_option autoImplicit false

def study (p : Person) (l : Prop) := p=«rabbi-yose-b-chalafta» ∨ (p=«rabbi-yehudah-b-ilai» ∧ ¬l)

def attribution18 : List String := ["תַּנִּי", "מִטָּמֵּא", "כֹּהֵן", "וְיוֹצֵא", "חוּצָה", "לָאָרֶץ", "לְדִינֵי", "מְמוֹנוֹת", "וּלְדִינֵי", "נְפָשׁוֹת", "וּלְקִידּוּשׁ", "הַחֹדֶשׁ", "וּלְעִיבּוּר", "שָׁנָה.", "לְהַצִּיל", "שָׂדֶה", "מִן", "הַגּוֹי", "וְאֲפִילוּ", "ליטור", "יוֹצֵא", "וְעוֹרֵר", "עָלֶיהָ.", "לִלְמוֹד", "תּוֹרָה", "וְלִישָּׂא", "אִשָּׁה.", "רִבִּי", "יוּדָה", "אוֹמֵר", "אִם", "יֵשּׁ", "לוֹ", "מֵאֵיכַן", "לִלְמוֹד", "אַל", "יִטָּמֵא.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "אֲפִילוּ", "יֵשּׁ", "לוֹ", "מֵאֵיכַן", "לִלְמוֹד", "תּוֹרָה", "יִטָּמֵא", "שֶׁלֹּא", "מִכָּל", "אָדָם", "זוֹכֶה", "לִלְמוֹד.", "אָמְרוּ", "עָלָיו", "עַל", "יוֹסֵף", "הַכֹּהֵן", "שֶׁהָיָה", "מִטָּמֵּא", "וְיוֹצֵא", "אַחַר", "רַבּוֹ", "לְצִידָן.", "אֲבָל", "אָמְרוּ", "אַל", "יֵצֵא", "כֹּהֵן", "לְחוּץ", "לָאָרֶץ", "אֶלָּא", "אִם", "כֵּן", "הִבְטִיחוּ", "לוֹ", "אִשָּׁה."]

def participant (p : Person) : Bool :=
  if p = «joseph-the-priest» then decide ((attribution18.drop 55).take 2 = ["יוֹסֵף", "הַכֹּהֵן"]) else
  false

theorem conflict (l : Prop) : (participant «joseph-the-priest» = true) ∧
    ((study «rabbi-yose-b-chalafta» l ∧ ¬study «rabbi-yehudah-b-ilai» l) ↔ l) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold study at *
  grind

theorem localTeacher (l : Prop) : (participant «joseph-the-priest» = true) ∧
    ((study «rabbi-yehudah-b-ilai» l ↔ study «rabbi-yose-b-chalafta» l) ↔ ¬l) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold study at *
  grind

end Talmud.StudyAbroad
