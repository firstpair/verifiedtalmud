import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EarlierFitness
open Catalog
set_option autoImplicit false

def waiting (p : Person) (a j l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (l ∧ (j ↔ a))

def attribution19 : List String := ["אִם", "לֹא", "יְדָעָהּ", "מִשֶּׁנַּעֲשָׂה", "פְצוּעַ", "דַּכָּא", "וּכְרוּת", "שָׁפְכָה", "הֲרֵי", "אֵילּוּ", "יֹאכְלוּ.", "אָמַר", "רִבִּי", "לָעְזָר.", "דְּרִבִּי", "לָעְזָר", "וּדְרִבִּי", "שִׁמְעוֹן", "הִיא.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "דִּבְרֵי", "הַכֹּל", "הִיא.", "שַׁנְיָיא", "הִיא", "הָכָא", "שֶׁלֹּא", "הוֹסִיף", "בָּהּ", "קִינְיָין", "אֶחָד", "לִפְסוֹל.", "אַתְיָין", "אִילֵּין", "פְּלוּגְוָותָא", "כְּאִינּוּן", "פְּלוּגְוָותָא.", "דְּאִיתְפַּלְּגוֹן.", "שׁוֹמֶרֶת", "יָבָם", "כּוֹהֶנֶת", "שֶׁנָּפְלָה", "לִפְנֵי", "שְׁנֵי", "כֹהֲנִים", "יְבָמִים.", "עָשָׂה", "בָהּ", "אֶחָד", "מֵהֶן", "מַאֲמָר.", "לא", "הִסְפִּיק", "לְכוֹנְסָהּ", "לַחוּפָּה", "שֶׁלַּנִּישׂוּאִין", "עַד", "שֶׁנַּעֲשֶׂה", "פְצוּעַ", "דַּכָּא", "וּכְרוּת", "שָׁפְכָה.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "מִכֵּיוָן", "שֶׁהִיא", "זְקוּקָה", "לְבִיאָה", "פְסוּלָה", "פּוֹסֶלֶת.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "לִכְשֶׁיִּבְעוֹל.", "הָיָה", "אֶחָד", "מֵהֶן", "כָּשֵׁר", "וְאֶחָד", "פָּסוּל", "אַף", "רִבִּי", "יוֹחָנָן", "מוֹדֶה.", "רִבִּי", "חִיָיה", "בַּר", "אָדָא", "בְּעָא", "קוֹמֵי", "רִבִּי", "מָנָא.", "עָשָׂה", "בָהּ", "הַכָּשֵׁר", "מַאֲמָר.", "אָמָר", "לֵיהּ.", "מַחֲלוֹקֶת", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution19.drop 11).take 3 = ["אָמַר", "רִבִּי", "לָעְזָר."]) else
  if p = «rabbi-elazar-b-shamua» then decide ((attribution19.drop 14).take 2 = ["דְּרִבִּי", "לָעְזָר"]) else
  if p = «shimon-bar-yochai» then decide ((attribution19.drop 16).take 2 = ["וּדְרִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution19.drop 64).take 5 = ["אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «rebbi-hiyya-b-ada» then decide ((attribution19.drop 89).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "אָדָא"]) else
  if p = «mana-levir-betrothal» then decide ((attribution19.drop 95).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem timing (a j l : Prop) (x : waiting «rabbi-yochanan-b-napacha» a j l) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-elazar-b-shamua» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rebbi-hiyya-b-ada» = true ∧
     participant «mana-levir-betrothal» = true) ∧
    ((l ∧ ¬j ↔ ¬a) ∧ (j → l)) := by
  refine ⟨by decide, ?_⟩
  unfold waiting at *
  grind

theorem onset (a j l : Prop) (x : waiting «rabbi-yochanan-b-napacha» a j l) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-elazar-b-shamua» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rebbi-hiyya-b-ada» = true ∧
     participant «mana-levir-betrothal» = true) ∧
    (waiting «rabbi-yochanan-b-napacha» True l l ∧ (waiting «rabbi-yochanan-b-napacha» True j l ↔ a)) := by
  refine ⟨by decide, ?_⟩
  unfold waiting at *
  grind

end Talmud.EarlierFitness
