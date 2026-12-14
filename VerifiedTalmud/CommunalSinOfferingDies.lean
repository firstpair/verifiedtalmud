import VerifiedTalmud.Catalog
/-! 6:1:13. The first flag marks a communal offering and the second selects Rabbi Yehuda’s view. Individual offerings follow the ordinary rule in this model. Count the offspring, the substitute and the offering whose owner died. Rabbi Mana is not modeled because two sages bear the name. -/
namespace Talmud.CommunalSinOfferingDies
open Catalog

def words : List String := ["שֶׁאֵין", "חַטַּאת", "צִיבּוּר", "מֵתָה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "תָּמוּת.", "וְקַשְׁיָא", "עַל", "דְּרִבִּי", "יְהוּדָה.", "וְיֵשׁ", "אַדַם", "מַגְרִיל", "לְמִיתָה", "מִשָּׁעָה", "רִאשׁוֹנָה.", "אָמַר", "רִבִּי", "אָבוּן.", "וְלֹא", "אַשְׁכַּחְנָן", "כֵּן", "עַל", "דְּרִבִּי", "אֱלִיעֶזֶר.", "דְּרִבִּי", "אֱלִיעֶזֶר", "אָמַר.", "יָמוּתוּ.", "אָמַר", "רִבִּי", "מָנָא.", "הֵן", "דְּאַתְּ", "מַקְשֵׁי", "לָהּ", "עַל", "דְּרִבִּי", "יְהוּדָה", "קְשִׁיתָהּ", "עַל", "דְּמַתְנִיתָה.", "דְּתַנִּינָן", "תַּמָּן.", "וְולַד", "חַטָּאת", "וּתְמוּרַת", "חַטָּאת", "וְחַטָּאת", "שֶׁמֵּתוּ", "בְעָלֶיהָ", "יָמוּתוּ.", "וְיֵשׁ", "אָדָם", "מֵימַר", "לְמִיתָה", "מִשָּׁעָה", "הָרִאשׁוֹנָה."]

abbrev dies (communal yehuda : Bool) := !communal || yehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 4 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "תָּמוּת."]) else
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 20).take 1 = ["אָבוּן."]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 25).take 2 = ["דְּרִבִּי", "אֱלִיעֶזֶר."]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 4 = ["שֶׁאֵין", "חַטַּאת", "צִיבּוּר", "מֵתָה."]) ∧
    (dies true y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 46).take 8 = ["וְולַד", "חַטָּאת", "וּתְמוּרַת", "חַטָּאת", "וְחַטָּאת", "שֶׁמֵּתוּ", "בְעָלֶיהָ", "יָמוּתוּ."]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CommunalSinOfferingDies
