import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ContextOfDefinition
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 6:1:4.
MODELING: Yohanan's reported category boundary is tested by eliminating two contexts where the distinction would have no effect. The residual context is the widow and high priest case. -/

def options (p : Person) (ordinary : Prop) (designated : Prop) (special : Prop) (distinction : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (ordinary ∨ designated ∨ special) ∧ (ordinary → ¬distinction) ∧ (designated → ¬distinction)

def attribution4 : List String := ["אֵי", "זוֹ", "הִיא", "הֶעֱרָיָיה.", "רַב", "יְהוּדָה", "בְשֵׁם", "רִבִּי", "שְׁמוּאֵל.", "עַד", "כְּדֵי", "שֶּׁתְּהֵא", "אֶצְבַּע", "נִרְאֵית", "בֵּין", "הַשְּׂפָיוֹת.", "רִבִּי", "יוֹחָנָן", "אָמַר", "עַד", "שֶׁתִּיכָנֵס", "הַעֲטָרָה.", "רִבִּי", "בָּא", "בַּר", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "נִכְנְסָה", "הָעֲטָרָה", "זוֹ", "הִיא", "גְמַר", "בִּיאָה.", "מַה", "אֲנָן", "קַיָימִין.", "אִם", "בִּשְׁאָר", "כָּל", "הָעֲרָיוֹת.", "עָשָׂה", "בָהֶן", "אֶת", "הַמְּעָרֶה", "כְגוֹמֵר.", "אִם", "בְּשִׁפְחָה", "חֲרוּפָה.", "עַד", "שֶׁיִּפְלוֹט.", "וְאָמַר", "רִבִּי", "יִרְמְיָה", "רִבִּי", "בָּא", "בַּר", "מָמָל", "בְּשֵׁם", "רַב.", "שִׁכְבַת", "זֶרַע", "עַד", "שֶּׁיִּפְלוֹט.", "אֶלָּא", "כֵן", "אֲנָן", "קַיָימִין", "בְּאַלְמָנָה", "לְכֹהֵן", "גָּדוֹל.", "וְאָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל.", "הֶעֱרָה", "בָהּ", "חַיָיב", "מִשּׁוּם", "חֲלָלָה.", "נִכְנְסָה", "עֲטָרָה", "חַיָיב", "מִשּׁוּם", "בִּיאָה.", "גָּמַר", "אֶת", "הַבִּיאָה", "חַיָיב", "מִשּׁוּם", "וְלֹא", "יְחַלֵּל", "זַרְעוֹ", "בְּעַמָּיו."]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution4.drop 4).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «shmuel-(amora)» then decide ((attribution4.drop 7).take 2 = ["רִבִּי", "שְׁמוּאֵל."]) else
  if p = «rabbi-abba-b-r-hiyya-b-abba» then decide ((attribution4.drop 22).take 4 = ["רִבִּי", "בָּא", "בַּר", "חִיָיה"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution4.drop 53).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((attribution4.drop 55).take 5 = ["רִבִּי", "בָּא", "בַּר", "מָמָל", "בְּשֵׁם"]) else
  if p = «rav» then decide ((attribution4.drop 59).take 2 = ["בְּשֵׁם", "רַב."]) else
  false

theorem residualCase (ordinary : Prop) (designated : Prop) (special : Prop) (distinction : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-abba-b-rebbi-mamal» = true ∧
     participant «rav» = true) ∧
    (options «rabbi-yochanan-b-napacha» ordinary designated special distinction → distinction → special ∧ ¬ordinary ∧ ¬designated) := by
  refine ⟨by decide, ?_⟩
  unfold options at *
  grind

theorem missingPremise (ordinary : Prop) (designated : Prop) (special : Prop) (distinction : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-abba-b-rebbi-mamal» = true ∧
     participant «rav» = true) ∧
    (distinction → ((ordinary ∨ designated ∨ special) ∧ (ordinary → ¬distinction) ∧ ¬special ↔ designated ∧ ¬ordinary ∧ ¬special)) := by
  refine ⟨by decide, ?_⟩
  grind

end Talmud.ContextOfDefinition
