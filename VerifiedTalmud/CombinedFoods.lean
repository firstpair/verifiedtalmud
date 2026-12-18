import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CombinedFoods
open Catalog

/- SOURCE: Jerusalem Nazir 6:1:1,8.
MODELING: Two questions kept separate. Bread soaked in wine is modeled by additive volumes with wine present. For the later overlap, independent case tallies are arithmetic only, without inferring legal aggregation. -/

def mixed (a : Person) (u wine bread : Nat) :=
  a = Person.akiva ∧ 0 < wine ∧ u ≤ wine + bread

def attribution8 : List String := ["טְרֵיפָה", "שֶׁעֲשָׂאָהּ", "נְבֵילָה.", "רִבִּי", "יָסָא", "בַּר", "בְּרַתֵּיהּ", "דְּרִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יִרְמְיָה.", "אִיתְפַּלְּגוֹן", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "רִבִּי", "יוֹחָנָן", "אוֹמֵר.", "חַיָיב", "שְׁתַּיִם.", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "אָמַר", "רִבִּי", "אֶלְעָזָר", "בֵּירִבִּי", "יוֹסֵי", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "וְדָא", "מְסַיְיעָא", "לְרִבִּי", "יוֹחָנָן.", "וְכָל", "נֶפֶשׁ", "אֲשֶׁר", "תֹּאכַל", "כָּל", "נְבֵילָה.", "מַה", "תַלְמוּד", "לוֹמַר", "וּטְרֵיפָה.", "אִם", "טְרֵיפָה", "חַיָה", "וַהֲלֹא", "כְּבָר", "נֶאֱמַר", "נְבֵילָה.", "אִם", "טְרֵיפָה", "מֵתָה", "הֲרֵי", "הִיא", "בִּכְלַל", "נְבֵילָה.", "וְיֵימַר", "נְבֵילָה", "הִיא.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "טַעֲמָא", "דְּרִבִּי", "יוֹסֵי", "לֹא", "תְשַׁקְּצוּ", "אֶת", "נַפְשׁוֹתֵיכֶם", "בַּבְּהֵמָה", "וּבָעוֹף.", "וַהֲלֹא", "אֵין", "לְךָ", "מְטַמֵּא", "אֶלָּא", "שְׁמוֹנָה", "שְׁרָצִים", "בִּלְבָד.", "אֶלָּא", "כְּשִׁיעוּר", "טוּמְאוֹתֵיהֶן", "כָּךְ", "הוּא", "שִׁיעוּר", "אֲכִילָתָן.", "הָתִיב", "רִבִּי", "אֶלְעָזָר.", "הֲרֵי", "אֵיבָרֵי", "בְּהֵמָה", "טְהוֹרִין", "מְטַמְּאִין", "כָּל", "שֶׁהֵן", "וַאֲכִילָתָן", "כְּזַיִת.", "וְקִבְּלָהּ.", "מַהוּ", "וְקִבְּלָהּ.", "כְּאִינַשׁ", "דַּאֲמַר.", "בַּעַל", "דִּינָא", "קִבְּלֵיהּ.", "חִיָיה", "בַּר", "בָּא", "אָמַר.", "לֹא", "כָּל", "נְבֵילָה.", "הַתּוֹרָה", "הִשְׁוָות", "כָּל", "הָאֲכִילוֹת", "שֶׁבַּתּוֹרָה", "כְּאַחַת.", "הָתִיב", "רִבִּי", "חֲנִינָה.", "הֲרֵי", "שְׁמוֹנָה", "שְׁרָצִים", "מְטַמִּין", "בְּכַעֲדַשָּׁה", "וַאֲכִילָתָן", "כְּזַיִת", "בֵּין", "לְדָם", "בֵּין", "לְבָשָׂר."]

def participant (p : Person) : Bool :=
  if p = «eleazar-ben-yose-nazir» then decide ((attribution8.drop 34).take 4 = ["רִבִּי", "אֶלְעָזָר", "בֵּירִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution8.drop 38).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹסֵי."]) else
  if p = «rabbi-abahu» then decide ((attribution8.drop 72).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yose-b-chanina» then decide ((attribution8.drop 75).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution8.drop 103).take 3 = ["הָתִיב", "רִבִּי", "אֶלְעָזָר."]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution8.drop 123).take 3 = ["חִיָיה", "בַּר", "בָּא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution8.drop 137).take 2 = ["רִבִּי", "חֲנִינָה."]) else
  false

theorem needed (u wine bread : Nat) (h : 0 < wine) :
    mixed Person.akiva u wine bread ↔ u - wine ≤ bread := by
  simp [mixed,h]
  omega

theorem boundary (u wine : Nat) (pos : 0 < wine) (low : wine < u) :
    mixed Person.akiva u wine (u-wine) ∧ ¬ mixed Person.akiva u wine (u-wine-1) := by
  rw [needed _ _ _ pos, needed _ _ _ pos]
  omega

def chain (speaker source first second : Person) (single overlap high low : Nat) :=
  speaker = «rebbi-yasa-b-rebbi-yasas-daughter» ∧ source = «rabbi-yirmeyah» ∧
  first = «rabbi-yochanan-b-napacha» ∧ second = «rabbi-shimon-b-lakish» ∧
  high = single + 2*overlap ∧ low = single + overlap

theorem inverse (a b : Nat) :
    (participant «eleazar-ben-yose-nazir» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    ((∃ s o, chain «rebbi-yasa-b-rebbi-yasas-daughter» «rabbi-yirmeyah»
      «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» s o a b) ↔
    b ≤ a ∧ a ≤ 2*b) := by
  refine ⟨by decide, ?_⟩
  simp only [chain, true_and]
  constructor
  · rintro ⟨s,o,h⟩
    omega
  · intro h
    exact ⟨2*b-a,a-b,by omega⟩

theorem recover (s o a b : Nat) (h : chain «rebbi-yasa-b-rebbi-yasas-daughter»
    «rabbi-yirmeyah» «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» s o a b) :
    (participant «eleazar-ben-yose-nazir» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (o = a-b ∧ s = 2*b-a) := by
  refine ⟨by decide, ?_⟩
  unfold chain at h
  omega

end Talmud.CombinedFoods
