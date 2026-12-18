import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 2:5:2. Yose distinguishes “I also” after a hundred-day vow from expressly matching its duration.
MODEL: The bare amoraic Yose is indexed provisionally as Yose bar Zevida. Independently track two start dates and ask when their endpoints agree.
-/
namespace Talmud.EchoDuration
open Catalog

def endpoint (v : Person) (same : Bool) (start : Nat) :=
  start + if v=«rabbi-yose-b-zevida» ∧ !same then 30 else 100

def attribution2 : List String := ["הלכה:", "הֲרֵינִי", "נָזִיר", "וְעָלַי", "לְגַלַּח", "נָזִיר", "כול׳.", "אָהֵן", "וַאֲנִי", "מִתְעַבֵּר", "לָהּ.", "וַאֲנִי", "עַל", "כָּל", "דִּיבּוּרוֹ", "אוֹ", "וַאֲנִי", "עַל", "חֲצִי", "דִיבּוּרוֹ.", "אִין", "תַּעַבְדִּינָהּ", "וַאֲנִי", "עַל", "כָּל", "דִּיבּוּרוֹ", "אָמַר.", "וַאֲנִי", "נָזִיר.", "אִין", "תַּעַבְדִּינָהּ", "וַאֲנִי", "עַל", "חֲצִי", "דִיבּוּרוֹ", "וְאָמַר.", "הֲרֵינִי", "נָזִיר.", "תַּנֵּי", "דְבֵית", "רִבִּי.", "וַאֲנִי", "עַל", "כָּל", "דִּיבּוּרוֹ.", "אָמַר", "רִבִּי", "יוֹסֵה.", "הָדָא", "אָמְרָה.", "אַחֵר", "שֶׁאָמַר.", "הֲרֵינִי", "נָזִיר", "מֵאָה", "יוֹם.", "וְשָׁמַע", "חֲבֵירוֹ", "וְאָמַר.", "וַאֲנִי.", "זֶה", "נָזִיר", "מֵאָה", "יוֹם", "וְזֶה", "נָזִיר", "לִשְׁלֹשִׁים", "יוֹם.", "עַד", "שֶׁיֹּאמַר.", "הֲרֵינִי", "כְמוֹתוֹ.", "הֲרֵינִי", "כָיוֹצֵא", "בוֹ.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "הֲרֵי", "עָלַי", "לְגַלַּח", "חֵצִי.", "וְחָזַר", "וְאָמַר.", "הֲרֵינִי", "נָזִיר.", "אִם", "גִּילַּח", "יוֹם", "שְׁלֹשִׁים", "יָצָא.", "אָמַר", "רִבִּי", "יוֹסֵה.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "הֲרֵינִי", "נָזִיר", "וְעָלַי", "לְגַלַּח", "נָזִיר.", "וְשָׁמַע", "חֲבֵירוֹ", "וְאָמַר", "וַאֲנִי.", "וְאָמַר", "וְעָלַי", "לְגַלַּח", "נָזִיר.", "אִם", "הָיוּ", "פִיקְחִין", "מְגַלְּחִין", "זֶה", "אֶת", "זֶה.", "הָא", "לְעַצְמָן", "לֹא.", "מִפְּנֵי", "שֶׁאָמַר.", "הֲרֵינִי", "נָזִיר", "וְעָלַי", "לְגַלַּח", "נָזִיר.", "אֲבָל", "אָמַר.", "הֲרֵי", "עָלַי", "לְגַלַּח", "חֲצִי", "נָזִיר.", "וְחָזַר", "וְאָמַר.", "הֲרֵינִי", "נָזִיר.", "אִם", "גִּילַּח", "לְעַצְמוֹ", "יָצָא.", "נִיחָא", "שֵׁינִי", "לְגַלַּח", "אֶת", "הָרִאשׁוֹן.", "רִאשׁוֹן", "מְגַלֵּחַ", "אֶת", "הַשֵּׁינִי.", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "זְעִירָא.", "זֹאת", "אוֹמֶרֶת", "שֶׁאָדָם", "קוֹבֵעַ", "עָלָיו", "קָרְבָּן", "נָזִיר", "וְעָתִיד", "לִיזוֹר.", "רִבִּי", "חִינְנָא", "בְשֵׁם", "רִבִּי", "זְעִירָא", "אָמַר", "תְּלַת.", "הָדָא", "אָמְרָה.", "אִם", "גִּילַּח", "לְעַצְמוֹ", "יָצָא.", "הָדָא", "אָמְרָה.", "שֶׁאָדָם", "קוֹבֵעַ", "לַחֲבֵירוֹ", "קָרְבָּן", "נְזִירוּת", "לִיזוֹר.", "הָדָא", "אָמְרָה.", "שֶׁאָדָם", "קוֹבֵעַ", "לַחֲבֵירוֹ", "קָרְבָּן", "נְזִירוּת", "שֶׁלֹֹּא", "מִדַּעְתּוֹ.", "אֲבָל", "אֵינוֹ", "מַפְרִישׁוֹ", "אֶלָּא", "מִדַּעְתּוֹ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((attribution2.drop 75).take 3 = ["תַּנֵּי", "רִבִּי", "חִיָיה."]) else
  if p = «rav-zera» then decide ((attribution2.drop 153).take 4 = ["בְשֵׁם", "רִבִּי", "זְעִירָא.", "זֹאת"]) else
  false

theorem coincidence (a b : Nat) :
    (participant «rabbi-chiyya» = true ∧
     participant «rav-zera» = true) ∧
    (endpoint «rabbi-yose-b-zevida» true a = endpoint «rabbi-yose-b-zevida» false b ↔ b=a+70) := by
  refine ⟨by decide, ?_⟩
  simp [endpoint] <;> omega

theorem gap (a : Nat) :
    (participant «rabbi-chiyya» = true ∧
     participant «rav-zera» = true) ∧
    (endpoint «rabbi-yose-b-zevida» true a - endpoint «rabbi-yose-b-zevida» false a = 70) := by
  refine ⟨by decide, ?_⟩
  simp [endpoint] <;> omega

theorem identify (a b : Nat) (h : a≤b) (k : b<a+70) (s t : Bool)
    (e : endpoint «rabbi-yose-b-zevida» s a = endpoint «rabbi-yose-b-zevida» t b) :
    (participant «rabbi-chiyya» = true ∧
     participant «rav-zera» = true) ∧
    (a=b ∧ s=t) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> simp [endpoint] at * <;> omega

end Talmud.EchoDuration
