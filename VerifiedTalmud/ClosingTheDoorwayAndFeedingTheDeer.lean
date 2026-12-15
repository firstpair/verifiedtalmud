import VerifiedTalmud.Catalog
/-! 13:7:1–2. Assume continuous confinement. Liability attaches to the sitter who first completes the barrier. Model the specific objection to providing care for an unprepared animal independently of who trapped it. -/
namespace Talmud.ClosingTheDoorwayAndFeedingTheDeer
open Catalog

def paragraph1 : List String := ["משנה:", "יָשַׁב", "אֶחָד", "עַל", "הַפֶּתַח", "וְלֹא", "מִילְאָהוּ", "וְיָשַׁב", "הַשֵּׁנִי", "וּמִילְאָהוּ", "הַשֵּׁנִי", "חַיָיב.", "יָשַׁב", "הָרִאשׁוֹן", "עַל", "הַפֶּתַח", "וּמִילְאָהוּ", "וּבָא", "הַשֵּׁנִי", "וְיָשַׁב", "לוֹ", "בְצִידּוֹ", "אַף", "עַל", "פִּי", "שֶׁעָמַד", "הָרִאשׁוֹן", "וְהָלַךְ", "לוֹ", "הָרִאשׁוֹן", "חַיָיב", "וְהַשֵּׁנִי", "פָּטוּר.", "לְמַה", "זֶּה", "דוֹמֶה.", "לְנוֹעֵל", "אֵֶת", "בֵּיתוֹ", "לְשׁוֹמְרוֹ", "וְנִמְצָא", "צְבִי", "שָׁמוּר", "בְּתוֹכוֹ:"]
def paragraph2 : List String := ["הלכה:", "ז׳.", "רִבִּי", "שַׁמַּי", "בָעֵי.", "מָהוּ", "לִיתֵּן", "לִפְנֵיהֶן", "מְזוֹנוֹת.", "יָיבֹא", "כְהַהִיא", "דְתַנִּינַן", "תַּמָּן.", "אֵין", "נוֹתְנִין", "מַיִם", "לִפְנֵי", "דְבוֹרִים", "וְלִפְנֵי", "יוֹנִים", "שֶׁבַּשּׁוֹבָךְ.", "שֶׁאֵין", "עוֹשִׂין", "תַּקָּנָה", "לְדָבָר", "שֶׁאֵינוֹ", "מִן", "הַמּוּכָן.", "וְהָכָא", "כֵן."]

def words : List String := paragraph1 ++ paragraph2
abbrev trappedBy (firstFilled secondFills : Bool) := (firstFilled, !firstFilled && secondFills)
abbrev barredCare (prepared provides : Bool) := !prepared && provides

def inPassage (p : Person) : Bool :=
  if p = «rebbi-shammai» then decide ((words.drop 46).take 2 = ["רִבִּי", "שַׁמַּי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rebbi-shammai» = true ∧
     (words.drop 7).take 5 = ["וְיָשַׁב", "הַשֵּׁנִי", "וּמִילְאָהוּ", "הַשֵּׁנִי", "חַיָיב."] ∧
     (words.drop 22).take 11 = ["אַף", "עַל", "פִּי", "שֶׁעָמַד", "הָרִאשׁוֹן", "וְהָלַךְ", "לוֹ", "הָרִאשׁוֹן", "חַיָיב", "וְהַשֵּׁנִי", "פָּטוּר."]) ∧
    (trappedBy f true = (f,!f)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    (inPassage «rebbi-shammai» = true ∧
     (words.drop 46).take 7 = ["רִבִּי", "שַׁמַּי", "בָעֵי.", "מָהוּ", "לִיתֵּן", "לִפְנֵיהֶן", "מְזוֹנוֹת."] ∧
     (words.drop 65).take 9 = ["שֶׁאֵין", "עוֹשִׂין", "תַּקָּנָה", "לְדָבָר", "שֶׁאֵינוֹ", "מִן", "הַמּוּכָן.", "וְהָכָא", "כֵן."]) ∧
    (barredCare p true = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ClosingTheDoorwayAndFeedingTheDeer
