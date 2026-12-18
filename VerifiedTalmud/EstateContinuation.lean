import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EstateContinuation
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 13:3:2–3.
MODELING: Use fixed positive combined monthly maintenance and whole coins. Rav’s twelve-month opening test is one view. Apply Yohanan’s continuation answer to the case that lawfully started under it, without assigning him the general choice of threshold. -/

def large (p : Person) (monthly value : Nat) :=
  p = rav ∧ 12*monthly ≤ value
def continuing (p : Person) (started : Prop) (current : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ started ∧ 0 < current

def attribution2 : List String := ["הלכה:", "אַדְמוֹן", "אָמַר", "שִׁבְעָה", "כול׳.", "כַּמָּה", "הֵן", "נְכָסִים", "מְרוּבִּין.", "רִבִּי", "זְעוּרָה", "רַב", "יְהוּדָה", "בְשֵׁם", "רַב.", "כְּדֵי", "שֶׁיְּהֵא", "שָׁם", "מָזוֹן", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ", "לְאֵילּוּ", "וּלְאֵילּוּ.", "שָׁמַע", "שְׁמוּאֵל", "וָמַר.", "זוֹ", "דִבְרֵי", "רַבָּן", "גַּמְלִיאֵל", "בְּרִבִּי.", "אֲבָל", "חֲכָמִים", "אוֹמְרִים.", "עַד", "שֶׁיִּבָּגוּרוּ", "אוֹ", "עַד", "שֶׁיִּנָּשְׂאוּ.", "בְּעוֹן", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "אַתְּ", "מַה", "שָׁמַעְתָּ", "מִן", "רִבִּי", "יוֹחָנָן.", "אָמַר", "לוֹן.", "נְפָרֵשׁ", "מִילֵּיהוֹן", "דְּרַבָּנִין", "מִן", "מִילֵּיהוֹן.", "נָתָן", "בַּר", "הוֹשַׁעְיָה", "בְעָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "הָיָה", "שָׁם", "מָזוֹן", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ", "וְנִתְמָעֵטוּ", "הַנְּכָסִים.", "אָמַר", "לֵיהּ.", "מִכֵּיוָן", "שֶׁהִתְחִילוּ", "הַיְּתוֹמִין", "לִהְיוֹת", "אוֹכְלִין", "בְּהֵיתֵר", "אוֹכְלִין", "וְהוֹלְכִין", "עַד", "שֶׁתִּיכְלֶה", "פְרוּטָה", "הָאַחֲרוֹנָה."]
def attribution3 : List String := ["מֵאֵימָתַי", "שָׁמִין", "לָהֶן.", "רִבִּי", "מָנָא", "אָמַר.", "שָׁמִין", "לָהֶן", "בַּסּוֹף.", "אָמַר", "לֵיהּ", "רִבִּי", "חֲנִינָה.", "מִילֵּיהוֹן", "דְּרַבָּנִין", "לֹא", "שָׁמְעִין", "לָךְ.", "דְּנָתָן", "בַּר", "הוֹשַׁעְיָה", "בְעָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "הָיָה", "שָׁם", "מָזוֹן", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ", "וְנִתְמָעֵטוּ", "הַנְּכָסִים.", "אָמַר", "לֵי.", "מִכֵּיוָן", "שֶׁהִתְחִילוּ", "הַיְּתוֹמִין", "לִהְיוֹת", "אוֹכְלִין", "בְּהֵיתֵר", "אוֹכְלִין", "וְהוֹלְכִין", "עַד", "שֶׁתִּיכְלֶה", "פְרוּטָה", "הָאַחֲרוֹנָה.", "אֶלָּא", "מִשָּׁעָה", "רִאשׁוֹנָה", "שָׁמִין", "לָהֶן.", "רַב", "חִסְדַּאי", "בָּעֵי.", "הָיָה", "שָׁם", "מָזוֹן", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ", "וְהוֹקִירוּ", "הַנְּכָסִים.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "דְּאָמַר", "רִבִּי", "חֲנִינָה", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "עָמְדוּ", "הַיְּתוֹמִין", "וּמָכְרוּ", "שֶׁלָּהֶן", "מָכְרוּ.", "וָכָא", "הוֹקִירוּ", "שֶׁלָּהֶן", "הוֹקִירוּ.", "לֹא", "הָיָה", "שָׁם", "מָזוֹן", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ", "מָהוּ", "שֶׁיֹּאמְרוּ", "בָנִים", "לְבָנוֹת.", "טְלוּ", "אֶת", "שֶׁלָּכֶם", "וּצְאוּ.", "אָמַר", "רִבִּי", "אַבָּא", "מָהוּ.", "מַתְנִיתָא", "אָמְרָה", "שֶׁאֵין", "אוֹמְרִין", "לָהֶן.", "דְּתַנִּינָן", "תַּמָּן.", "אִם", "אָמְרוּ", "הַיְתוֹמִין.", "הֲרֵי", "אָנוּ", "מַעֲלִין", "עַל", "נִיכְסֵי", "אָבִינוּ", "יוֹתֵר", "דֵינָר.", "כְּדֵי", "שֶׁיִּטְּלוּ", "כְתוּבַּת", "אִימָּן.", "אֵין", "שׁוֹמְעִין", "לָהֶן", "אֶלָּא", "שָׁמִין", "אֶת", "הַנְּכָסִים", "בְּבֵית", "דִּין."]

def participant (p : Person) : Bool :=
  if p = «admon» then decide ((attribution2.drop 1).take 1 = ["אַדְמוֹן"]) else
  if p = «rav-zera» then decide ((attribution2.drop 9).take 2 = ["רִבִּי", "זְעוּרָה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution2.drop 11).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «shmuel-(amora)» then decide ((attribution2.drop 24).take 2 = ["שָׁמַע", "שְׁמוּאֵל"]) else
  if p = «rabban-gamliel-b-rabbi-(iii)» then decide ((attribution2.drop 29).take 3 = ["רַבָּן", "גַּמְלִיאֵל", "בְּרִבִּי."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution2.drop 41).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹסֵי."]) else
  if p = «rebbi-nathan-b-hoshaiah» then decide ((attribution2.drop 57).take 3 = ["נָתָן", "בַּר", "הוֹשַׁעְיָה"]) else
  if p = «mana-estate-appraisal» then decide ((attribution3.drop 3).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution3.drop 10).take 3 = ["לֵיהּ", "רִבִּי", "חֲנִינָה."]) else
  if p = «rav-chisda» then decide ((attribution3.drop 52).take 2 = ["רַב", "חִסְדַּאי"]) else
  if p = «rabbi-assi» then decide ((attribution3.drop 69).take 2 = ["רִבִּי", "יָסָא"]) else
  if p = «rabbi-abba» then decide ((attribution3.drop 99).take 2 = ["רִבִּי", "אַבָּא"]) else
  false

theorem gap (m start current : Nat) :
    (participant «admon» = true ∧
     participant «rav-zera» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabban-gamliel-b-rabbi-(iii)» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-nathan-b-hoshaiah» = true ∧
     participant «mana-estate-appraisal» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rav-chisda» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-abba» = true) ∧
    ((continuing «rabbi-yochanan-b-napacha» (large rav m start) current ∧
      ¬large rav m current) ↔ 12*m ≤ start ∧ 0 < current ∧ current < 12*m) := by
  refine ⟨by decide, ?_⟩
  simp [large,continuing]
  <;> omega

theorem drop (m start lost : Nat) (h : large rav m start) :
    (participant «admon» = true ∧
     participant «rav-zera» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabban-gamliel-b-rabbi-(iii)» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-nathan-b-hoshaiah» = true ∧
     participant «mana-estate-appraisal» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rav-chisda» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-abba» = true) ∧
    ((continuing «rabbi-yochanan-b-napacha» (large rav m start) (start-lost) ∧
      ¬large rav m (start-lost)) ↔ start-12*m < lost ∧ lost < start) := by
  refine ⟨by decide, ?_⟩
  simp [large,continuing] at *
  <;> omega

theorem history (m : Nat) (pos : 0 < m) :
    (participant «admon» = true ∧
     participant «rav-zera» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabban-gamliel-b-rabbi-(iii)» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-nathan-b-hoshaiah» = true ∧
     participant «mana-estate-appraisal» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rav-chisda» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-abba» = true) ∧
    (¬∃ f : Nat → Prop, ∀ start current, current ≤ start →
      (f current ↔ continuing «rabbi-yochanan-b-napacha» (large rav m start) current)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩
  have a := h 1 1 (by omega)
  have b := h (12*m) 1 (by omega)
  simp [large,continuing] at a b
  grind

end Talmud.EstateContinuation
