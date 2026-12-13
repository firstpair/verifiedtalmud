import VerifiedTalmud.Catalog
/-! 1:2:1. After a court retracts, the contrast of home and travel differs from Rabbi Shimon’s exemption only for the person who could hear of the retraction. In the exchange with Rabbi Akiva, Ben Azzai points to the opportunity to learn. Where that opportunity is absent, both tests give exemption. -/
namespace Talmud.CourtRetractionAbroad
open Catalog

def words : List String := ["משנה:", "הוֹרוּ", "בֵית", "דִּין", "וְיָדְעוּ", "שֶׁטָּעוּ", "וְחָזְרוּ", "בָהֶן", "בֵּין", "שֶׁהֵבִיאוּ", "כַפָּרָתָן", "וּבֵין", "שֶׁלֹּא", "הֵבִיאוּ", "כַפָּרָתָן", "וְהָלַךְ", "וְעָשָׂה", "עַל", "פִּיהֶן", "רִבִּי", "שִׁמְעוֹן", "פּוֹטֵר", "וְרִבִּי", "לִעֶזֶר", "אוֹמֵר", "סָפֵק.", "אֵיזֶהוּ", "סָפֵק", "יָשַׁב", "לוֹ", "בְתוֹךְ", "בֵּיתוֹ", "חַיָיב.", "הָלַךְ", "לוֹ", "לִמְדִינַת", "הַיָּם", "פָּטוּר.", "אָמַר", "רִבִּי", "עֲקִיבָה", "מוֹדֶה", "אֲנִי", "בָזֶה", "שֶׁהוּא", "קָרוֹב", "לִפְטוֹר", "מִן", "הַחוֹבָה.", "אָמַר", "לוֹ", "בֶן", "עַזַּאי", "מַה", "שָׁנָה", "זֶה", "מִן", "הַיּוֹשֵׁב", "בְּבֵיתוֹ", "שֶׁהַיּוֹשֵׁב", "בְּבֵיתוֹ", "אֶיפְשַׁר", "הָיָה", "לוֹ", "שֶׁיִּשְׁמַע", "וְזֶה", "לֹא", "הָיָה", "אֶיפְשַׁר", "לוֹ", "שֶׁיִּשְׁמַע:"]

def liability (shimon couldHear : Bool) := !shimon && couldHear

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 19).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-akiva» then decide ((words.drop 39).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 51).take 2 = ["בֶן", "עַזַּאי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 19).take 3 = ["רִבִּי", "שִׁמְעוֹן", "פּוֹטֵר"] ∧
     (words.drop 28).take 10 = ["יָשַׁב", "לוֹ", "בְתוֹךְ", "בֵּיתוֹ", "חַיָיב.", "הָלַךְ", "לוֹ", "לִמְדִינַת", "הַיָּם", "פָּטוּר."]) ∧
    (liability true h ≠ liability false h ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 59).take 12 = ["שֶׁהַיּוֹשֵׁב", "בְּבֵיתוֹ", "אֶיפְשַׁר", "הָיָה", "לוֹ", "שֶׁיִּשְׁמַע", "וְזֶה", "לֹא", "הָיָה", "אֶיפְשַׁר", "לוֹ", "שֶׁיִּשְׁמַע:"]) ∧
    ((liability false h = false ∧ liability true h = false) ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.CourtRetractionAbroad
