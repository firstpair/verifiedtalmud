import VerifiedTalmud.Catalog
/-! 18:3:2–4. Distinguish ordinary assistance from the extra measure to encourage nursing. The comparison tracks what the report lists for each day. The text has turned to a woman giving birth. Model only Shmuel’s inclusion of the summer case within this report. -/
namespace Talmud.BirthAssistanceAndSummerFire
open Catalog

def paragraph2 : List String := ["הלכה:", "אֵין", "מְיַילְּדִין", "אֶת", "הַבְּהֵמָה", "וכו׳.", "אֵי", "זֶהוּ", "הַסִּיּוּעַ.", "מֵבִיא", "יַיִן", "וְנוֹפֵחַ", "לְתוֹךְ", "חוֹטָמוֹ.", "וְנוֹתֵן", "יָדוֹ", "לְמַטָּה", "וּמְקַבְּלוֹ.", "וְשׁוֹמֵט", "דַּדֶּיהָ", "וְנוֹתֵן", "לְתוֹךְ", "פִּיו.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "אַף", "מְרַחֲמִין", "עַל", "הַבְּהֵמָה", "בְיוֹם", "טוֹב.", "כֵּיצַד", "עוֹשֶׂה.", "נוֹתֵן", "גּוּשׁ", "שֶׁלְמֶלַח", "עַל", "רַחְמָהּ", "וְהִיא", "רוֹצָה", "לְהַנִּיק", "בְּנָהּ."]
def paragraph3 : List String := ["וְקוֹרִין", "לָהּ", "חֲכָמָה", "מִמָּקוֹם", "לְמָקוֹם.", "כַּיי", "דְתַנִּינָן", "תַּמָּן.", "וְלֹא", "זוֹ", "בִלְבַד", "אֶלָּא", "אֲפִילוּ", "חֲכָמָה", "הַבָּאָה", "לְיַלֵּד."]
def paragraph4 : List String := ["וּמְחַלְּלִין", "עָלֶיהָ", "אֶת", "הַשַּׁבָּת.", "שְׁמוּאֵל", "אָמַר.", "עוֹשִׂין", "לָהּ", "מְדוּרָה", "אֲפִילוּ", "בִתָקוּפַת", "תַּמּוּז."]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev animal (festival nursing : Bool) := !nursing || festival
abbrev fireForMother (birth _summer : Bool) := birth

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 23).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 65).take 1 = ["שְׁמוּאֵל"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 3 = ["אֵי", "זֶהוּ", "הַסִּיּוּעַ."] ∧
     (words.drop 23).take 11 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "אַף", "מְרַחֲמִין", "עַל", "הַבְּהֵמָה", "בְיוֹם", "טוֹב."]) ∧
    (animal true n ≠ animal false n ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 45).take 5 = ["וְקוֹרִין", "לָהּ", "חֲכָמָה", "מִמָּקוֹם", "לְמָקוֹם."] ∧
     (words.drop 65).take 8 = ["שְׁמוּאֵל", "אָמַר.", "עוֹשִׂין", "לָהּ", "מְדוּרָה", "אֲפִילוּ", "בִתָקוּפַת", "תַּמּוּז."]) ∧
    (fireForMother true s = true ∧ fireForMother true s = fireForMother true false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BirthAssistanceAndSummerFire
