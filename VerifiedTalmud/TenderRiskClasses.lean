import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TenderRiskClasses
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 4:4:8.
MODELING: Use Ulla bar Ishmael's two explanations for withholding public announcement on the listed classes alone. Treat them as disjoint inputs. -/

def flight (p : Person) (slave : Prop) := p=«ulla-bar-yishmael» ∧ slave

def theft (p : Person) (document : Prop) (movable : Prop) := p=«ulla-bar-yishmael» ∧ (document ∨ movable)

def attribution8 : List String := ["תַּנֵּי.", "עֲבָדִים", "וּשְׁפָחוֹת", "וּמִּיטַּלְטְלִין", "אֵין", "לָהֶם", "אִיגֶּרֶת", "בִּיקּוֹרֶת.", "מָהוּ", "אִיגֶּרֶת", "בִּיקּוֹרֶת.", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "אָמַר.", "אַכְרָזָה.", "עוּלָּא", "בַר", "יִשְׁמָעֵאל", "אָמַר.", "עֲבָדִים", "שֶׁלֹּא", "יִבְרְחוּ.", "שְׁטָרוֹת", "וּמִּיטַּלְטְלִין", "שֶׁלֹּא", "יִיגָּנֵבוּ.", "רִבִּי", "בָּא", "בַר", "כֹּהֵן", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵה.", "לֵית", "הָדָא", "אָמְרָה", "שֶׁעֲבָדִים", "נִפְדִּין", "בִּשְׁלֹשָׁה.", "אָמַר", "לֵיהּ.", "אִין.", "אָמַר", "לֵיהּ.", "וְהָא", "תַנִּינָן", "וּבַקַּרְקָעוֹת", "תִּשְׁעָה", "וְכֹהֵן", "וְאָדָם", "כַּיּוֹצֵא", "בָהֶן.", "אָמַר", "לֵיהּ.", "אָדָם", "דְּהָכָא", "בֶּן", "חוֹרִין", "הוּא.", "חִינְנָה", "בַר", "שֶׁלֶמְיָה", "בְּשֵׁם", "רַב.", "אֲתַא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "וּבְעָא", "מֵיעֲבַד", "כְּרַבָּנִן.", "אֲמַר", "לוֹ", "רִבִּי", "לָעְזָר", "בֶּן", "פְּרָטָא", "בֶּן", "בְּנוֹ", "שֶׁלְרִבִּי", "לָעְזָר", "בֶּן", "פְּרָטָא.", "רִבִּי.", "לֹא", "כָּךְ", "לִימַּדְתַּנִי", "בִשֵׁם", "זְקֵינֶיךָ.", "אֶלָּא", "אִם", "כֵּן", "עָשׂוּ", "אִיגֶּרֶת", "בִּיקּוֹרֶת.", "וַחֲזַר", "בֵּיהּ", "וַעֲבֲד", "כְּרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((attribution8.drop 11).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי"]) else
  if p = «rebbi-abba-b-cohen» then decide ((attribution8.drop 28).take 4 = ["רִבִּי", "בָּא", "בַר", "כֹּהֵן"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution8.drop 34).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  if p = «rav-hinnana-b-shelamya» then decide ((attribution8.drop 62).take 3 = ["חִינְנָה", "בַר", "שֶׁלֶמְיָה"]) else
  if p = «rav» then decide ((attribution8.drop 65).take 2 = ["בְּשֵׁם", "רַב."]) else
  if p = «rabi» then decide ((attribution8.drop 68).take 3 = ["עוֹבְדָא", "קוֹמֵי", "רִבִּי"]) else
  if p = «rabbi-elazar-b-parta-grandson» then decide ((attribution8.drop 76).take 4 = ["רִבִּי", "לָעְזָר", "בֶּן", "פְּרָטָא"]) else
  if p = «rabbi-elazar-b-parta» then decide ((attribution8.drop 82).take 4 = ["שֶׁלְרִבִּי", "לָעְזָר", "בֶּן", "פְּרָטָא."]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution8.drop 101).take 4 = ["כְּרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל."]) else
  false

theorem omittedDocuments (slave : Prop) (document : Prop) (movable : Prop) : (participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rebbi-abba-b-cohen» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rav-hinnana-b-shelamya» = true ∧
     participant «rav» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-elazar-b-parta-grandson» = true ∧
     participant «rabbi-elazar-b-parta» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    ((flight «ulla-bar-yishmael» slave ∨ theft «ulla-bar-yishmael» document movable) ∧ ¬(slave ∨ movable) ↔ document ∧ ¬slave ∧ ¬movable) := by
  refine ⟨by decide, ?_⟩
  unfold flight theft at *
  grind

theorem oneReasonAtATime (slave : Prop) (document : Prop) (movable : Prop) : (participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rebbi-abba-b-cohen» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rav-hinnana-b-shelamya» = true ∧
     participant «rav» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-elazar-b-parta-grandson» = true ∧
     participant «rabbi-elazar-b-parta» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    ((slave ∨ document ∨ movable) → ¬(slave ∧ (document ∨ movable)) → (flight «ulla-bar-yishmael» slave ↔ ¬theft «ulla-bar-yishmael» document movable)) := by
  refine ⟨by decide, ?_⟩
  unfold flight theft at *
  grind

end Talmud.TenderRiskClasses
