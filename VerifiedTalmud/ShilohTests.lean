import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 1:12:3. Yose ben Ilay reconciles dwelling and house. Zeira supplies a minimum. In 1:12:5 Simeon bar Miasha asks about the visible site.
MODEL: Keep construction and visibility separate.
-/
namespace Talmud.ShilohTests
open Catalog

def structureFits (report : Person) (stone curtains : Prop) :=
  report = «rebbi-yose-b-rebbi-ilay» ∧ stone ∧ curtains

def visible (asker : Person) (strict : Bool) (town tent : Prop) :=
  asker = «rebbi-simeon-b-miasha» ∧ town ∧ (strict = true → tent)

def attribution3 : List String := ["רִבִּי", "פִינְחָס", "בְּשֵׁם", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "אֵילָעִאי.", "כָּתוּב", "אֶחָד", "אוֹמֵר.", "וַיִּטּשׁ", "מִשְׁכַּן", "שִׁילֹה.", "וְכָתוּב", "אַחֵר", "אוֹמֵר", "וַתְּבִיאֵהוּ", "בֵית", "יי", "שִׁלֹה.", "הָא", "כֵיצַד.", "בַּיִת", "שֶׁלְאֲבָנִים", "מִלְּמַטָּן", "וִירִיעוֹת", "מִלְּמַעֲלָן.", "וְהִיא", "הָיְתָה", "מְנוּחָה.", "אָמַר", "רִבִּי", "זְעוּרָה.", "וּבִלְבַד", "עֲשָׂרָה", "טְפָחִים", "כְּבִנְיַין", "הַבַּיִת.", "וְהָא", "תַנֵּי.", "כְּשֵׁם", "שֶׁהָיָה", "אוֹהֶל", "מוֹעֵד", "נָטוּי", "כָּךְ", "אוֹהֶל", "שֶׁבְּשִׁילֹה", "נָטּוּי.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "קְרָסָיו", "קְרָשָׁיו", "בְּרִיחָיו", "וַאֲדָנָיו", "וְעַמּוּדָיו.", "וְהָיוֹ", "הַקְּרָסִים", "נִרְאִין", "מִתּוֹכוֹ", "כְּכוֹכָבִים", "בָּרָקִיעַ."]
def attribution5 : List String := ["רִבִּי", "לָעְזָר", "בְּשֶׁם", "רִבִּי", "הוֹשַׁעְיָה.", "מִמָּה", "שֶׁנֶּאֶכְלוּ", "קֳדָשִׁים", "קַלִּים", "וּמַעֲשֵׂר", "שֵׁינִי", "בְּכָל", "הָרוֹאֶה", "לֹא", "צָרַךְ", "הַשּׁוֹנֶה", "לְהַזְהִיר", "עַל", "אֲכִילָתָן", "אֶלָּא", "עַל", "עֲלִיָיתָן.", "מַה", "טַעַם.", "הִשָּׁמֶר", "לְךָ", "פֶּן", "תַּעֲלֶה", "עוֹלוֹתֶיךָ.", "פֶּן", "תַּעֲלֶה", "עֲלִיָיתֶיךָ.", "רִבִּי", "שִׁמְעוֹן", "בַּר", "מִיָישָׁא", "בְּעָא", "קוֹמֵי", "רִבִּי", "לָעְזָר.", "מָהוּ", "הָרוֹאֶה.", "שִׁילֹה", "אוֹ", "שִׁילֹה", "וּמִשְׁכַּן", "שִׁילֹה.", "אָמַר", "לֵיהּ.", "שִׁילֹה", "וּמִשְׁכַּן", "שִׁילֹה.", "כְּגוֹן", "הָדָא", "בֵית", "מָעוֹן.", "אֶלָּא", "שֶׁזֶּה", "מַפְסִיק", "וְזֶה", "אֵינוֹ", "מַפְסִיק."]

def participant (p : Person) : Bool :=
  if p = «rabbi-pinchas» then decide ((attribution3.drop 0).take 2 = ["רִבִּי", "פִינְחָס"]) else
  if p = «rav-zera» then decide ((attribution3.drop 31).take 2 = ["רִבִּי", "זְעוּרָה."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution3.drop 50).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution5.drop 0).take 3 = ["רִבִּי", "לָעְזָר", "בְּשֶׁם"]) else
  if p = «rabbi-oshaya» then decide ((attribution5.drop 3).take 2 = ["רִבִּי", "הוֹשַׁעְיָה."]) else
  false

theorem additional (s c : Prop) (n : Nat) :
    (participant «rabbi-pinchas» = true ∧
     participant «rav-zera» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    ((structureFits «rebbi-yose-b-rebbi-ilay» s c ∧
      ¬ (structureFits «rebbi-yose-b-rebbi-ilay» s c ∧ 10 ≤ n)) ↔
      s ∧ c ∧ n < 10) := by
  refine ⟨by decide, ?_⟩
  simp [structureFits]; grind

theorem lineOfSight (t s : Prop) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-oshaya» = true) ∧
    ((visible «rebbi-simeon-b-miasha» false t s ∧
      ¬ visible «rebbi-simeon-b-miasha» true t s) ↔ t ∧ ¬ s) := by
  refine ⟨by decide, ?_⟩
  simp [visible]; grind

theorem implication (s : Prop) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-oshaya» = true) ∧
    ((∀ t, visible «rebbi-simeon-b-miasha» false t s →
      visible «rebbi-simeon-b-miasha» true t s) ↔ s) := by
  refine ⟨by decide, ?_⟩
  simp [visible]
  exact ⟨fun h => (h True trivial).2, fun h _ q => ⟨q,h⟩⟩

end Talmud.ShilohTests
