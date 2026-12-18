import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.QualificationDisclosure
open Catalog
set_option autoImplicit false

def advice (p : Person) (q f d : Prop) := p=«rabbi-ammi» ∧ (q ∧ (¬f → d))

def attribution2 : List String := ["הלכה:", "אֵי", "זֶהוּ", "פְּצוּעַ", "דַכָּא", "כול׳.", "פְּצוּעַ.", "הָיִיתִי", "אוֹמֵר.", "עֵינוֹ.", "תַּלְמוּד", "לוֹמַר", "שָׁפְכָה.", "פָּצוּעַ", "שֶׁבְּצַד", "שָׁפְכָה.", "אִם", "פָּצוּעַ", "שֶׁבְּצַד", "שָׁפְכָה", "עֵינוֹ", "שֶׁבְּצַד", "חוֹטְמוֹ.", "תַּלְמוּד", "לוֹמַר", "דַּכָּא.", "שֶׁבָּא", "בֵּין", "עֲקֵיבָיו.", "אָמַר", "רִבִּי", "חַגַּיי", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "אֵין", "לָךְ", "נָמוּךְ", "בָּאָדָם", "בְּשָּׁעָה", "שֶׁהוּא", "יוֹשֵׁב", "אֶלָּא", "בֵּיצָיו", "בִּלְבַד.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "וְיֵאוּת.", "תֵּדַע", "לָךְ", "שֶׁהוּא", "כֵן.", "שֶׁבְּכוּלָּן", "כְּתִיב", "דּוֹרוֹת", "חוּץ", "מִזֶּה", "שֶׁאֵינוֹ", "מוֹלִיד.", "וְלֹא", "סוֹף", "דָּבָר", "נִפְצְעָה", "אֶלָּא", "אֲפִילוּ", "נִימוֹקָה", "אֲפִילוּ", "יְבֵשָׁה", "אֲפִילוּ", "חֲסֵרָה.", "תַּנֵּי.", "רִבִּי", "יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה", "אוֹמֵר.", "שָׁמַעְתִּי", "בְכֶרֶם", "בְּיַבְנֶה.", "כָּל", "שֶׁאֵין", "לוֹ", "אֶלָּא", "בֵיצָה", "אַחַת", "אֶינוֹ", "מוֹלִיד", "וְהוּא", "סָרִיס", "חַמָּה.", "אָמַר", "רִבִּי", "יוֹסֵי.", "שָׁמַעְתִּי", "הֲלָכָה", "כְרִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה.", "וְלֶית", "אֲנָא", "יְדַע", "מִן", "מַה", "שְׁמָעִית.", "אָמַר", "רִבִּי", "אִימִּי.", "לֹא", "הֲוָה", "רִבִּי", "יוֹסֵי", "שְׁמַע", "לָהּ", "מִן", "בַּר", "נַשׁ", "זָעִיר.", "שְׁמוּאֵל", "אָמַר.", "אִם", "יָבוֹא", "לְפָנַיי", "בַּעַל", "בֵּיצָה", "אַחַת", "אֲנִי", "מַכְשִּׁירוֹ.", "רִבִּי", "חוּנָה", "אָמַר.", "דּוּ", "סָבַר", "כְּרִבִּי", "יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן.", "אָמַר", "רִבִּי", "יוּדָן", "בַּר", "חָנִין.", "וּבִלְבַד", "שֶׁל", "יָמִין.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "אִימִּי.", "אָמַר", "לָהּ.", "אִין", "בְּרַתִּי", "דְּאַתְּ", "שַׁרְיָיה", "לֵיהּ.", "אֶלָּא", "הֲוֵי", "יְדָעָה", "דְלָא", "מוֹלִיד.", "וַהֲוָה", "רִבִּי", "זְעִירָא", "מְקַלֵּס", "לָהּ", "דּוּ", "מֵשִׂים", "מִילְּתָא", "עַל", "בְּרָרָא."]

def participant (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((attribution2.drop 30).take 2 = ["רִבִּי", "חַגַּיי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution2.drop 32).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹסֵי."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution2.drop 46).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((attribution2.drop 74).take 8 = ["רִבִּי", "יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((attribution2.drop 102).take 4 = ["כְרִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה."]) else
  if p = «shmuel-(amora)» then decide ((attribution2.drop 125).take 2 = ["שְׁמוּאֵל", "אָמַר."]) else
  if p = «rebbi-huna» then decide ((attribution2.drop 135).take 2 = ["רִבִּי", "חוּנָה"]) else
  if p = «yudan-bar-hanin» then decide ((attribution2.drop 147).take 4 = ["רִבִּי", "יוּדָן", "בַּר", "חָנִין."]) else
  if p = «rav-zera» then decide ((attribution2.drop 172).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem warning (q f : Prop) : (participant «rabbi-haggai» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     participant «rabbi-yohanan-b-berokah» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rebbi-huna» = true ∧
     participant «yudan-bar-hanin» = true ∧
     participant «rav-zera» = true) ∧
    ((advice «rabbi-ammi» q f True ∧ ¬advice «rabbi-ammi» q f False) ↔ q ∧ ¬f) := by
  refine ⟨by decide, ?_⟩
  unfold advice at *
  grind

theorem independent (f : Prop) : (participant «rabbi-haggai» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     participant «rabbi-yohanan-b-berokah» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rebbi-huna» = true ∧
     participant «yudan-bar-hanin» = true ∧
     participant «rav-zera» = true) ∧
    (advice «rabbi-ammi» True f True ∧ ¬ advice «rabbi-ammi» False f True) := by
  refine ⟨by decide, ?_⟩
  unfold advice at *
  grind

end Talmud.QualificationDisclosure
