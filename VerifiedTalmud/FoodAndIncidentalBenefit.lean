import VerifiedTalmud.Catalog
import VerifiedTalmud.PassingAnimals
/-! 2:3:1. For an even loss use its half as the unit. Fruit and vegetables count as ordinary food, clothing and vessels as atypical. Use Ammi’s restriction of Reish Lakish’s exemption to the walking animal kicking a recumbent one. In the earlier three-case model, this is exactly where the totals for Reish Lakish and Yoḥanan can diverge. Compare benefit alone for ordinary public eating with the special liability reported in Hoshaia’s name and discussed by Rav and Ilfai. Assume full food damages in the special case, with benefit bounded by that loss. -/
namespace Talmud.FoodAndIncidentalBenefit
open Catalog

def words : List String := ["משנה:", "כֵּיצַד", "הַשֵּׁן", "מוּעֶדֶת", "לוֹכַל", "אֶת", "הָרָאוּי", "לוֹ.", "הַבְּהֵמָה", "מוּעֶדֶת", "לוֹכַל", "פֵּירוֹת", "אוֹ", "יְרָקוֹת.", "אָכְלָה", "כְסוּת", "אוֹ", "כֵלִים", "מְשַׁלֵּם", "חֲצִי", "נֶזֶק.", "בַּמֶּה", "דְבָרִים", "אֲמוּרִים.", "בִּרְשׁוּת", "הַנִּיזָּק", "אֲבָל", "בִּרְשׁוּת", "הָרַבִּים", "פָּטוּר.", "וְאִם", "נֶהֱנֵית", "מְשַׁלֵּם", "מַה", "שֶׁנֶּהֱנֵית."]
def context2s3p2 : List String := ["הלכה:", "כֵּיצַד", "הַשֵּׁן", "מוּעֶדֶת", "כול׳.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "עַל", "הָרִאשׁוֹנָה", "הוּשְּׁבָה.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "עַל", "כּוּלָּהּ", "הוּשְּׁבָה.", "מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרֵישׁ", "לָקִישׁ.", "תַּמָּן", "אָמַר", "רֵישׁ", "לָקִישׁ", "בְּשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "עָמְדָה", "וְאָכְלָה", "מִפֵּירוֹת", "הַצְּבוּרִין", "חַיֶיבֶת.", "וָכָא", "הוּא", "אָמַר", "אָכֵין.", "אָמְרֵי.", "תַּמָּן", "בְשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "בְּרַם", "הָכָא", "בְשֵׁם", "גַּרְמֵיהּ.", "מִילְּתֵיהּ", "דְּרֵישׁ", "לָקִישׁ", "אָמְרָה", "בָּעֲטָה", "מְהַלֶּכֶת", "בָּרְבוּצָה", "פָּטוּר.", "מִילְּתֵיהּ", "דְּרִבִּי", "יוֹחָנָן", "אָמְרָה", "בָּעֲטָה", "מְהַלֶּכֶת", "בָּרְבוּצָה", "חַיָיב.", "לֹא", "סוֹף", "דָּבָר", "בָּעֲטָה", "מְהַלֶּכֶת", "בָּרְבוּצָה", "אוֹ", "רְבוּצָה", "בַמְהַלֶּכֶת.", "בָּעֲטָה", "מְהַלֶּכֶת", "בַּמְהַלֶּכֶת.", "אָמַר", "רִבִּי", "אִמִּי", "לֹא", "אָמַר", "רֵישׁ", "לָקִישׁ", "אֶלָּא", "בָּעֲטָה", "מְהַלֶּכֶת", "בָּרְבוּצָה", "פְּטוּרָה.", "אֲבָל", "רְבוּצָה", "בַמְהַלֶּכֶת", "אוֹ", "מְהַלֶּכֶת", "בַּמְהַלֶּכֶת", "חַיֶיבֶת.", "תַּנֵּי", "רִבִּי", "הוֹשַׁעְיָה.", "כּוּלָּהּ", "פָּטוּר.", "טַעֲמָא", "דְּרִבִּי", "הוֹשַׁעְיָה.", "אֵין", "קֶרֶן", "בִּרְשׁוּת", "הָרַבִּים.", "רַב", "אָמַר.", "עָמְדָה", "וְאָכְלָה", "מִפֵּירוֹת", "הַצְּבוּרִין", "[חַיֶיבֶת].", "מַה", "הִיקִּלוּ", "בְּשֵׁן", "שֶׁאָכְלָה", "מְהַלֶּכֶת", "בֵּין", "הָעוֹמֶדֶת.", "חוֹמֶר", "בַּקֶּרֶן", "שֶׁבָּעֲטָה", "מְהַלֶּכֶת", "אֶת", "הָעוֹמֶדֶת.", "אִילְפַיי", "אָמַר.", "עָמְדָה", "וְאָכְלָה", "מִפֵּירוֹת", "הַצְּבוּרִין", "חַיֶיבֶת.", "מַה", "הִיקִּלוּ", "בְּשֵׁן", "שֶׁאָכְלָה", "מְהַלֶּכֶת", "{בֵּין", "הָעוֹמֶדֶת}", "[מִן", "הַמְהַלֶּכֶת].", "חוֹמֶר", "בַּקֶּרֶן", "שֶׁבָּעֲטָה", "מְהַלֶּכֶת", "אֶת", "הַמְּהַלֶּכֶת."]


def privateDamages (food : Bool) (half : Nat) := if food then 2*half else half
def publicEating (stoppedAtHeap : Bool) (benefit full : Nat) :=
  if stoppedAtHeap then full else benefit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context2s3p2.drop 5).take 3 = ["רֵישׁ", "לָקִישׁ", "אָמַר."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context2s3p2.drop 11).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר."]) else
  if p = «rabbi-oshaya» then decide ((context2s3p2.drop 25).take 3 = ["בְּשֵׁם", "רִבִּי", "הוֹשַׁעְיָה."]) else
  if p = «rabbi-ammi» then decide ((context2s3p2.drop 74).take 3 = ["אָמַר", "רִבִּי", "אִמִּי"]) else
  if p = «rav» then decide ((context2s3p2.drop 105).take 2 = ["רַב", "אָמַר."]) else
  if p = «rebbi-ilfay» then decide ((context2s3p2.drop 125).take 2 = ["אִילְפַיי", "אָמַר."]) else
  false

theorem ordinaryFood (h : Nat) :
    ((words.drop 8).take 6 = ["הַבְּהֵמָה", "מוּעֶדֶת", "לוֹכַל", "פֵּירוֹת", "אוֹ", "יְרָקוֹת."] ∧
     (words.drop 14).take 7 = ["אָכְלָה", "כְסוּת", "אוֹ", "כֵלִים", "מְשַׁלֵּם", "חֲצִי", "נֶזֶק."]) ∧
    (privateDamages true h - privateDamages false h = h ∧ (privateDamages true h = privateDamages false h ↔ h = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [privateDamages] <;> omega

theorem scopeOfQualification (a b c : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 21).take 3 = ["בַּמֶּה", "דְבָרִים", "אֲמוּרִים."] ∧
     (words.drop 24).take 6 = ["בִּרְשׁוּת", "הַנִּיזָּק", "אֲבָל", "בִּרְשׁוּת", "הָרַבִּים", "פָּטוּר."]) ∧
    (PassingAnimals.charged «rabbi-yochanan-b-napacha» a b c = PassingAnimals.charged «rabbi-shimon-b-lakish» a b c ↔ a = 0) := by
  refine ⟨by decide, ?_⟩
  rw [PassingAnimals.difference]
  omega

theorem stoppingAtProduce (b n : Nat) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rebbi-ilfay» = true ∧
     (words.drop 26).take 4 = ["אֲבָל", "בִּרְשׁוּת", "הָרַבִּים", "פָּטוּר."] ∧
     (words.drop 30).take 5 = ["וְאִם", "נֶהֱנֵית", "מְשַׁלֵּם", "מַה", "שֶׁנֶּהֱנֵית."]) ∧
    (b ≤ n → (publicEating false b n < publicEating true b n ↔ b < n)) := by
  refine ⟨by decide, ?_⟩
  simp [publicEating]

end Talmud.FoodAndIncidentalBenefit
