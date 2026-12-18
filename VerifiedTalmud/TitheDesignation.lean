import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TitheDesignation
open Catalog
set_option autoImplicit false

def effect (p : Person) (m r : Prop) := p=«rabbi-meir» ∧ ¬m ∧ ¬r ∨ p=«rabbi-yehudah-b-ilai» ∧ m ∧ r

def attribution24 : List String := ["תַּנִּי", "כּוּלָּן", "שֶׁקָּרָא", "שֵׁם", "לִתְרוּמַת", "מַעֲשֵׂר", "אוֹ", "לְמַעֲשֵׂר", "שֵׁנִי", "שֶׁלָּהֶן", "מַה", "שֶׁעָשָׂה", "עָשׂוּי.", "רִבִּי", "לָעְזָר", "אָמַר", "חוּץ", "מִשְּׁיָרֵי", "מְנָחוֹת.", "רִבִּי", "יִרְמְיָה", "אָמַר", "הַשְּׁאָר", "בְּמַחְלוֹקֶת.", "רִבִּי", "יוֹסֵי", "בָּעֵי", "הַיידָה", "מַחְלוֹקֶת.", "מַה", "נָן", "קַיָימִין", "אִין", "כְּרִבִּי", "מֵאִיר", "הִיא", "מַעֲשֵׂר", "הִיא", "שְׁיָרֵי", "מְנָחוֹת", "לֹא", "עָשָׂה", "כְּלוּם.", "אִין", "כְּרִבִּי", "יוּדָה", "מַה", "שֶׁעָשָׂה", "עָשׂוּי.", "אָמַר", "רִבִּי", "מָנָא", "אָזְלִית", "לְקֵיסָרִין", "וְשָׁמְעִית", "רִבִּי", "חִזְקִיָּה", "יָתִיב", "וּמַתְנֵי", "הַמְקַדֵּשׁ", "בְּחֶלְקוֹ", "בְּקָדְשֵּׁי", "קֳדָשִׁים", "אוֹ", "בָקֳדָשִׁים", "קַלִּים", "אֵינָהּ", "מְקוּדֶּשֶׁת.", "רִבִּי", "לָעְזָר", "אָמַר", "דִּבְרֵי", "הַכֹּל.", "רִבִּי", "יוֹחָנָן", "אָמַר", "בְּמַחְלוֹקֶת.", "וְאָמְרִית", "לֵיהּ", "מֲנָן", "שָׁמַע", "רִבִּי", "הָדָא", "מִילְתָא", "וְאָמַר", "לִי", "מִן", "רִבִּי", "יִרְמְיָה.", "וְאָמְרִית", "יְאוּת", "רִבִּי", "יִרְמְיָה", "דְּהוּא", "שָׁמַע", "הָדָא", "דְּרִבִּי", "לָעְזָר", "דִּבְרֵי", "הַכֹּל", "הִיא", "דְּאָמַר", "בְּמַחְלוֹקֶת.", "רִבִּי", "יוֹסֵי", "דְּלָא", "שְׁמִיעַ", "לֵיהּ", "צְרִיכָא", "לֵיהּ", "הוּא", "דּוּ", "אָמַר", "הַיידָה", "מַחְלוֹקֶת.", "אִין", "כְּרִבִּי", "מֵאִיר", "הִיא", "מַעֲשֵׂר", "שֵׁנִי", "הִיא", "שְׁיָרֵי", "מְנָחוֹת", "הִיא", "לֹא", "עָשָׂה", "כְּלוּם.", "אִין", "כְּרִבִּי", "יוּדָה", "מַה", "שֶׁעָשָׂה", "עָשׂוּי."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution24.drop 13).take 4 = ["רִבִּי", "לָעְזָר", "אָמַר", "חוּץ"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution24.drop 19).take 4 = ["רִבִּי", "יִרְמְיָה", "אָמַר", "הַשְּׁאָר"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution24.drop 24).take 3 = ["רִבִּי", "יוֹסֵי", "בָּעֵי"]) else
  if p = «mana-demai-first-chapter» then decide ((attribution24.drop 50).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-hizkiyah» then decide ((attribution24.drop 55).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution24.drop 73).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem exception (m r : Prop) (x : m) (y : ¬r) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «mana-demai-first-chapter» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬effect «rabbi-meir» m r ∧ ¬effect «rabbi-yehudah-b-ilai» m r) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold effect at *
  grind

theorem allocation (m r : Prop) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «mana-demai-first-chapter» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((effect «rabbi-meir» m r ∨ effect «rabbi-yehudah-b-ilai» m r) ↔ (m ↔ r)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold effect at *
  grind

end Talmud.TitheDesignation
