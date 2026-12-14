import VerifiedTalmud.Catalog
/-! 1:1:5–6. One who actually disqualifies is not himself disqualified, so one who only plotted, a lesser case, certainly is not. Threshold 2 is the level of the one who acted. The word “wicked” appears with those liable to death and with those liable to lashes; as no payment accompanies death, none accompanies lashes. Rabbi Lazar beside Rabbi Yoḥanan is taken as ben Pedat. -/
namespace Talmud.NoMoneyBesideLashes
open Catalog

def paragraph5 : List String := ["בַּר", "פְּדָיָיה", "אָמַר.", "הַמְחַלֵּל", "לֹא", "נִתְחַלֵּל", "הֵיאַךְ", "זֶה", "מִתְחַלֵּל."]
def paragraph6 : List String := ["עֵדִים", "שֶׁנִּזְדַּמְּמוּ.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "שֶׁקֶר", "שֶׁקֶר.", "עֵדִים", "שֶׁנִּזְדַּמְּמוּ", "וְחָזְרוּ", "וְנִשְׁתַּקְּרוּ.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "שֶׁקֶר", "שֶׁקֶר.", "רִבִּי", "לָעְזָר", "אָמַר.", "רָשָׁע", "רָשָׁע.", "נֶאֱמַר", "רָשָׁע", "בִּמְחוּיָיבֵי", "מִיתוֹת", "וְנֶאֱמַר", "רָשָׁע", "בִּמְחוּיָיבֵי", "מַכּוֹת.", "מַה", "רָשָׁע", "שֶׁנֶּאֱמַר", "בִּמְחוּיָיבֵי", "מִיתוֹת", "אֵין", "מָמוֹן", "אֶצֶל", "מִיתָה.", "אַף", "רָשָׁע", "שֶׁנֶּאֱמַר", "בִּמְחוּיָיבֵי", "מַכּוֹת", "אֵין", "מָמוֹן", "אֶצֶל", "מַכּוֹת."]

def words : List String := paragraph5 ++ paragraph6
abbrev severity (acted : Bool) : Nat := if acted then 2 else 1
abbrev disqualified (threshold : Nat) (acted : Bool) := decide (severity acted > threshold)
abbrev paysMoney (death lashes : Bool) := !(death || lashes)

def inPassage (p : Person) : Bool :=
  if p = «bar-pedaiah» then decide ((words.drop 0).take 2 = ["בַּר", "פְּדָיָיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 26).take 1 = ["לָעְזָר"]) else
  false

theorem textualCase  :
    (inPassage «bar-pedaiah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 6 = ["הַמְחַלֵּל", "לֹא", "נִתְחַלֵּל", "הֵיאַךְ", "זֶה", "מִתְחַלֵּל."]) ∧
    (severity false < severity true ∧ disqualified 2 true = false ∧ disqualified 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d l : Bool) :
    (inPassage «bar-pedaiah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 43).take 4 = ["אֵין", "מָמוֹן", "אֶצֶל", "מִיתָה."] ∧
     (words.drop 52).take 4 = ["אֵין", "מָמוֹן", "אֶצֶל", "מַכּוֹת."]) ∧
    (paysMoney d l = true ↔ (d = false ∧ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

end Talmud.NoMoneyBesideLashes
