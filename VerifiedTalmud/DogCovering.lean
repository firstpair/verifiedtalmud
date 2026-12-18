import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DogCovering
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:4:7.
MODELING: Use the English corrective reading for the first purpose and leave mixed intentions unsettled. Attribute the paired directions to the report transmitted by Rav Judah. -/

def rules (p : Person) (punitive : Prop) (protective : Prop) (allowed : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (punitive → ¬allowed) ∧ (protective → allowed)

def attribution7 : List String := ["פָּרָתוֹ", "שֶׁל", "רַבִּי", "אֶלְעָזָר", "בֶּן", "עֲזַרְיָה", "הָיְתָה", "יוֹצְאָה", "בִרְצוּעָה", "שֶׁבֵּין", "קַרְנֶיהָ", "שֶׁלֹּא", "בִרְצוֹן", "חֲכָמִים.", "רִבִּי", "בָּא", "וְרִבִּי", "שְׁמוּאֵל", "תְּרֵיהוֹן", "אָמְרִין.", "דִּבְרֵי", "חֲכָמִים.", "אֲפִילוּ", "לְהִימָּשֵׁךְ", "בָּהּ", "אָסוּר.", "רִבִּי", "בָּא", "בְשֵׁם", "שְׁמוּאֵל.", "אִם", "הָיְתָה", "קַרְנָהּ", "קְדוּחָה", "מוּתָּר.", "אָמַר", "רִבִּי", "יוֹסֵי.", "קַשְׁיָיתָהּ", "קוֹמֵי", "רִבִּי", "בָּא", "וָמַר.", "לֹא", "תַנִּינָן", "אֶלָּא", "הַנָּקָה", "בַחֲטָם.", "רִבִּי", "זְעִירָה", "בְשֵׁם", "שְׁמוּאֵל.", "שׁוּר", "שֶׁעִיסּוּקוֹ", "רַע", "יוֹצֵא", "בַּפְרוּמְבִּיָּא", "שֶׁלּוֹ.", "וְרַבּוֹתֵינוּ", "שֶׁבַּגּוֹלָה", "נָהֲגוּ", "כֵן.", "רִבִּי", "לִיָיא", "רַב", "יְהוּדָה", "בְשֵׁם", "שִׁמְעוֹן", "בַּר", "חִיָיא.", "כֶּלֶב", "יוֹצֵא", "בַסּוֹגֵר", "שֶׁלּוֹ.", "אִם", "לְחַכּוֹת", "בּוֹ", "אָסוּר.", "אִם", "בִּשְׁבִיל", "שֶׁלֹּא", "לֶאֱכוֹל", "אַפְסָרוֹ", "מוּתָּר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((attribution7.drop 2).take 4 = ["רַבִּי", "אֶלְעָזָר", "בֶּן", "עֲזַרְיָה"]) else
  if p = «rabbi-abba» then decide ((attribution7.drop 26).take 4 = ["רִבִּי", "בָּא", "בְשֵׁם", "שְׁמוּאֵל."]) else
  if p = «shmuel-(amora)» then decide ((attribution7.drop 48).take 4 = ["רִבִּי", "זְעִירָה", "בְשֵׁם", "שְׁמוּאֵל."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution7.drop 36).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  if p = «rav-zera» then decide ((attribution7.drop 48).take 2 = ["רִבִּי", "זְעִירָה"]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution7.drop 62).take 2 = ["רִבִּי", "לִיָיא"]) else
  if p = «simeon-b-hiyya» then decide ((attribution7.drop 67).take 3 = ["שִׁמְעוֹן", "בַּר", "חִיָיא."]) else
  false

theorem mixedConflict (punitive : Prop) (protective : Prop) (allowed : Prop) : (participant «rabbi-elazar-b-azaryah» = true ∧
     participant «rabbi-abba» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «simeon-b-hiyya» = true) ∧
    (rules «rav-yehudah-b-yechezkel» punitive protective allowed → punitive → ¬protective) := by
  refine ⟨by decide, ?_⟩
  unfold rules at *
  grind

theorem exclusiveIntent (punitive : Prop) (protective : Prop) (allowed : Prop) : (participant «rabbi-elazar-b-azaryah» = true ∧
     participant «rabbi-abba» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «simeon-b-hiyya» = true) ∧
    (¬(punitive ↔ protective) → (rules «rav-yehudah-b-yechezkel» punitive protective allowed ↔ (allowed ↔ protective))) := by
  refine ⟨by decide, ?_⟩
  unfold rules at *
  grind

end Talmud.DogCovering
