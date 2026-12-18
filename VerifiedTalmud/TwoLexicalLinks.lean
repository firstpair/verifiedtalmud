import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwoLexicalLinks
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:7:2.
MODELING: Isolate the structure of the scriptural derivations. The report from Abbahu uses two successive lexical bridges through qadesh, the parallel report a direct bridge through to'eva. Compare sufficiency of these paths alone. -/

def chain (p : Person) (firstLink : Prop) (secondLink : Prop) := p=«rabbi-abahu» ∧ firstLink ∧ secondLink

def supported (firstLink : Prop) (secondLink : Prop) (directLink : Prop) := (firstLink ∧ secondLink) ∨ directLink

def attribution2 : List String := ["הלכה:", "הַבָא", "עַל", "הַזְּכוּר.", "אַזְהָרָה", "לָבֹא", "עַל", "הַזְּכוּר", "מְנַיִין.", "וְאֶת", "זָכָר", "לֹא", "תִשְׁכַּב", "מִשְׁכְּבֵי", "אִשָּׁה.", "כָּרֵת", "מְנַיִין.", "כִּי", "כָּל", "אֲשֶׁר", "יַעֲשֶׂה", "מִכֹּל", "הַתּוֹעֵבוֹת", "הָאֵלֶּה", "וְנִכְרְתוּ", "וגו׳.", "עוֹנֶשׁ", "מְנַיִין.", "וְאִישׁ", "אֲשֶׁר", "יִשְׁכַּב", "אֶת", "זָכָר", "מִשְׁכְּבֵי", "אִשָּׁה", "תּוֹעֵיבָה", "עָשׂוּ", "שְׁנֵיהֶם", "מוֹת", "יוּמָתוּ", "דְּמֵיהֶם", "בָּם.", "אַתְּ", "יְלִיף", "דְּמֵיהֶם", "בָּם", "מִדְּמֵיהֶם", "בָּם.", "עַד", "כְּדוֹן", "לַשּׁוֹכֵב.", "לַנִּשְׁכַּב", "מְנַיִין.", "וְאֶת", "זָכָר", "לֹא", "תִשְׁכַּב", "מִשְׁכְּבֵי", "אִשָּׁה.", "קְרֵי", "בֵיהּ.", "לֹא", "תִישַּׁכָּב.", "עַד", "כְּדוֹן", "כְּרִבִּי", "עֲקִיבָה.", "כְּרִבִּי", "יִשְׁמָעֵאל.", "לֹא", "יִהְיֶה", "קָדֵשׁ", "מִבְּנֵי", "יִשְׂרָאֵל.", "כָּרֵת", "לַנִּשְׁכַּב", "כְּרִבִּי", "יִשְׁמָעֵאל", "מְנַיִין.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "אַבָּהוּ.", "נֶאֱמַר", "כָּאן", "קָדֵשׁ", "וְנֶאֱמַר", "לְהַלָּן", "וְגַם", "קָדֵשׁ", "הָיָה", "בָאָרֶץ.", "אַתְּ", "לָמֵד", "קָדֵשׁ", "מִקָּדֵשׁ", "וְקָדֵשׁ", "מִתּוֹעֵבָה.", "רִבִּי", "חִיָיה", "בַּר", "אָדָא", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "תּוֹעֵיבָה", "מִתּוֹעֵיבָה.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּרִבִּי", "בּוּן.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "תּוֹעֵבָה", "עָשׂוּ", "שְׁנֵיהֶם.", "שְׁנֵיהֶם", "בִּסְקִילָה.", "שְׁנֵיהֶם", "בְּאַזְהָרָה.", "שְׁנֵיהֶן", "בְּהִכָּרֵת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((attribution2.drop 65).take 2 = ["כְּרִבִּי", "עֲקִיבָה."]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution2.drop 67).take 2 = ["כְּרִבִּי", "יִשְׁמָעֵאל."]) else
  if p = «rabbi-yirmeyah» then decide ((attribution2.drop 79).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rebbi-hiyya-b-ada» then decide ((attribution2.drop 99).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "אָדָא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution2.drop 104).take 2 = ["רִבִּי", "חֲנִינָה."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution2.drop 109).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּרִבִּי", "בּוּן."]) else
  false

theorem independentRoute (firstLink : Prop) (secondLink : Prop) (directLink : Prop) : (participant «rabbi-akiva» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-hiyya-b-ada» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (supported firstLink secondLink directLink ∧ ¬chain «rabbi-abahu» firstLink secondLink ↔ directLink ∧ (¬firstLink ∨ ¬secondLink)) := by
  refine ⟨by decide, ?_⟩
  unfold chain supported at *
  grind

theorem whenOneBridgeMatters (secondLink : Prop) (directLink : Prop) : (participant «rabbi-akiva» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-hiyya-b-ada» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (¬(supported True secondLink directLink ↔ supported False secondLink directLink) ↔ secondLink ∧ ¬directLink) := by
  refine ⟨by decide, ?_⟩
  unfold supported at *
  grind

end Talmud.TwoLexicalLinks
