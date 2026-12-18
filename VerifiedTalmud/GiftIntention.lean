import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 10:4:6. Yohanan allows a change of mind, defending a sincere original yes. Rav describes his own practice.
MODEL: Compare sincere promises against the stronger personal standard of keeping the instruction.
-/
namespace Talmud.GiftIntention
open Catalog

def meets (v : Person) (sincere kept : Prop) :=
  sincere ∧ (v=«rabbi-yochanan-b-napacha» ∨ kept)

def attribution6 : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "אָמַר", "לִיתֵּן", "מַתָּנָה", "לַחֲבֵירוֹ", "וּבִיקֵּשׁ", "לַחֲזוֹר", "בּוֹ", "חוֹזֵר", "בּוֹ.", "קָם", "רִבִּי", "יוֹסֵי", "עִם", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "אָמַר", "לֵיהּ", "הָהֵן", "לָאו", "צֶדֶק", "וְהִין", "צֶדֶק", "אָמַר", "בְּשָׁעָה", "שֶׁאָמַר", "הִין", "שֶׁל", "צֶדֶק", "הָיָה.", "רַב", "פְּלִיג", "דְּרַב", "אָמַר", "כַּד", "אֲנָא", "אָמַר", "לִבְנֵי", "בֵיתִי", "לִיתֵּן", "מַתָּנָה", "לְבַר", "נַשׁ", "לֵינָה", "חָזַר", "בִּי.", "מַתְנִיתָא", "פְלִיגָא", "עַל", "רַב", "אֵימָתַי", "אָמְרוּ", "הַמְּטַלְטְלִין", "נִקְנִין", "בִּמְשִׁיכָה", "בִּרְשׁוּת", "הָרַבִּים", "אוֹ", "בְחָצֵר", "שֶׁאֵינָהּ", "שֶׁל", "שְׁנֵיהֶן", "בִּרְשוּת", "הַלּוֹקֵחַ", "כֵּיוָן", "שֶׁקִּיבֵּל", "עָלָיו", "בִּרְשׁוּת", "הַמּוֹכֵר", "לֹא", "קָנָה", "עַד", "שֶׁיַּגְבִּיהַּ", "אוֹ", "עַד", "שֶׁיִּמְשׁוֹךְ", "וְיוֹצִא", "אֶת", "כֹּל", "מֵרְשׁוּת", "הַבְּעָלִים", "בִּרְשׁוּת", "זֶה", "שֶׁהָיוּ", "מוּפְקָדִין", "אֶצְלוֹ", "לֹא", "קָנָה", "עַד", "שֶׁיְּזַכֵּינוּ", "בָהֶן", "אוֹ", "עַד", "שֶׁיַּשְׂכִּיר", "לוֹ", "אֶת", "מְקוֹמָן.", "מַה", "עֲבַד", "לָהּ", "רַב", "כָּאן", "כְּשֶׁהֶעֱמִידוֹ", "עִמּוֹ", "כָּאן", "כְּשֶׁלֹּא", "הֶעֱמִידוֹ", "עִמּוֹ.", "רַב", "פְּלִיג", "דְּרַב", "אָמַר", "כַּד", "אֲנָא", "אָמַר", "לִבְנֵי", "בֵיתִי", "לִיתֵּן", "מַתָּנָה", "לְבַר", "נַשׁ", "לֵינָה", "חָזַר", "בִּי.", "תֵּדָע", "לָךְ", "חַד", "בַּר", "נַשׁ", "אַפְקִיד", "עֵירָבוֹן", "עַל", "מִילְחָא", "וְיָקְרָת.", "אָתָא", "לְגַבֵּי", "רַב", "אָמַר", "לֵיהּ", "אוֹ", "יִתֵּן", "לוֹ", "כָּל", "עֵירָבוֹנוֹ", "אוֹ", "יִמְסוֹר", "לוֹ", "לְמִי", "שֶׁפָּרַע.", "מִחְלְפָא", "שִׁיטָּתֵיהּ", "דְּרַב.", "תַּמָּן", "הוּא", "אָמַר", "כַּד", "אֲנָא", "אָמַר", "לִבְנֵי", "בֵיתִי", "לִיתֵּן", "מִתָּנָה", "לְבַר", "נַשׁ", "לֵינָה", "חָזַר", "בִּי.", "וְכָא", "הוּא", "אָמַר", "הָכֵין.", "תַּמָּן", "לְמִידַּת", "הַדִּין", "הוּא", "וּמַה", "דְרַב", "נְהִיג", "לְמִידַּת", "חֲסִידוּת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-zavdi» then decide ((attribution6.drop 0).take 5 = ["רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "רִבִּי"]) else
  if p = «rabbi-abahu» then decide ((attribution6.drop 4).take 3 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם"]) else
  false

theorem exception (s k : Prop) :
    (participant «rabbi-yaakov-b-zavdi» = true ∧
     participant «rabbi-abahu» = true) ∧
    ((meets «rabbi-yochanan-b-napacha» s k ∧ ¬meets «rav» s k) ↔ s ∧ ¬k) := by
  refine ⟨by decide, ?_⟩
  simp [meets,«rabbi-yochanan-b-napacha»,«rav»]; grind

theorem practice (s k : Nat → Prop) :
    (participant «rabbi-yaakov-b-zavdi» = true ∧
     participant «rabbi-abahu» = true) ∧
    ((∀ i, meets «rav» (s i) (k i)) ↔
     (∀ i, meets «rabbi-yochanan-b-napacha» (s i) (k i)) ∧ ∀ i, k i) := by
  refine ⟨by decide, ?_⟩
  simp [meets,«rabbi-yochanan-b-napacha»,«rav»]; grind

end Talmud.GiftIntention
