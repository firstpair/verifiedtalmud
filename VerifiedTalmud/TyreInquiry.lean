import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TyreInquiry
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 1:4:4.
MODELING: Simeon ben Johanan requests verification. Model eight consecutive days in the reported royal inscription as a half-open interval. No inference that this duration alone decides purchasing rules. -/

def during (asker signer : Person) (start d : Nat) :=
  asker = «rebbi-simeon-b-johanan» ∧ signer = «king-diocletian» ∧ start ≤ d ∧ d < start+8

def attribution4 : List String := ["רִבִּי", "חִיָיה", "בַּר", "וָוה", "שְׁלַח", "מִיזְבּוֹן", "לֵיהּ", "סַנְדָּל", "מִן", "יְרִידָה", "דּצוֹר.", "אָמַר", "לֵיהּ", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "וְאַתְּ", "מִלּוֹקְחֵי", "יְרִיד.", "אָמַר", "לֵיהּ.", "וְאַתְּ", "לֹא", "לָקַחְתָּ", "קְלוֹסְקִין", "מִיָּמֶיךָ.", "אָמַר", "לֵיהּ.", "שַׁנְיָיא", "הִיא.", "דָּמַר", "רִבִּי", "יוֹחָנָן.", "לֹא", "אָסְרוּ", "דָבָר", "שֶׁהוּא", "חַיֵּי", "נֶפֶשׁ.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחָנָן", "שָׁלַח", "שָׁאַל", "לְרִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹצָדָק.", "לֵית", "אַתְּ", "בְּדִיק", "לֵיהּ", "אָהֵן", "יְרִידָה", "דְצוֹר", "מָהוּ.", "אֲמַר", "לֵיהּ.", "אִין.", "יְהַב", "תַּרְתֵּין", "לִיטְרִין", "דְּפִּילְפְּלִין", "לְאיסקרנדה.", "עָאַל", "וְאַשְׁכַּח", "כְּתִיב", "תַּמָּן.", "אֲנָא", "דִּיֹּקְלֶטִיָאנוּס", "מַלְכָּא", "שְׁכָנִית", "אָהֵן", "יְרִידָה", "דְצוֹר", "לְגַדְיָה", "דְאֶרַקְלִיֻּס", "אָחִי", "תְּמַנְיָא", "יוֹמִין.", "רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן", "שָׁאַל", "לְרִבִּי", "חֲנִינָה.", "יְרִיד", "עֲזָה", "מָהוּ.", "אָמַר", "לֵיהּ.", "הָלַכְתָּ", "לְצוֹר", "מִיָּמֶיךָ", "וְרָאִיתָ", "יִשְׂרָאֵל", "וְגוֹי", "שֶׁהֵן", "שׁוּתָפִין", "בִּקְדֵירָה", "וְאֵינוֹ", "חוֹשֵׁשׁ", "שֶׁמָּא", "נִיעֵר", "הַגּוֹי", "בִקְדֵירָה.", "וְקַשְׁיָא.", "הוּא", "שָׁאַל", "לֵיהּ", "דָּא", "וּמֵגִיב", "לֵיהּ", "דָּא.", "אֶלָּא", "בְגִין", "דְּלֵית", "רִבִּי", "חֲנִינָה", "אֲמַר", "מִילָּה", "דְּלָא", "שְׁמָעָהּ", "מִיּוֹמוֹי", "בְּגִין", "כֵּן", "הוּא", "שָׁאַל", "לֵיהּ", "דָּא", "וּמֵגִיב", "לֵיהּ", "דָּא.", "אֲתַא", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "אַבָּא", "בַּר", "בַּר", "חָנָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "לֹא", "אָסְרוּ", "אֶלָּא", "כְגוֹן", "יְרִידָהּ", "שֶׁלְּבוֹטְנָה.", "וְתַנֵּי", "כֵן.", "ג׳", "יְרִידִין", "הֵן.", "יְרִיד", "עֲזָה", "יְרִיד", "עַכֹּו", "יְרִידָהּ", "שֶׁלְּבוֹטְנָה.", "וְהַמְחוּוָּר", "שֶׁבְּכוּלָּן", "יְרִיד", "בּוֹטְנָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((attribution4.drop 0).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "וָוה"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution4.drop 13).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution4.drop 31).take 3 = ["דָּמַר", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((attribution4.drop 46).take 4 = ["לְרִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹצָדָק."]) else
  if p = «heraklius-tyre-inscription» then decide ((attribution4.drop 78).take 1 = ["דְאֶרַקְלִיֻּס"]) else
  if p = «rabbi-yitzhak-b-nahman» then decide ((attribution4.drop 82).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution4.drop 87).take 2 = ["לְרִבִּי", "חֲנִינָה."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution4.drop 137).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution4.drop 141).take 4 = ["אַבָּא", "בַּר", "בַּר", "חָנָה"]) else
  false

theorem possibleStarts (d s : Nat) :
    (participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shimon-b-yehotsadak» = true ∧
     participant «heraklius-tyre-inscription» = true) ∧
    (during «rebbi-simeon-b-johanan» «king-diocletian» s d ↔ d-7 ≤ s ∧ s ≤ d) := by
  refine ⟨by decide, ?_⟩
  simp [during]
  omega

theorem pin (d s : Nat) :
    (participant «rabbi-shimon-b-yehotsadak» = true ∧
     participant «heraklius-tyre-inscription» = true ∧
     participant «rabbi-yitzhak-b-nahman» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbah-bar-bar-chanah» = true) ∧
    ((during «rebbi-simeon-b-johanan» «king-diocletian» s d ∧
     during «rebbi-simeon-b-johanan» «king-diocletian» s (d+7)) ↔ s=d) := by
  refine ⟨by decide, ?_⟩
  simp [during]
  omega

end Talmud.TyreInquiry
