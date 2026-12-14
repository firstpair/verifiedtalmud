import VerifiedTalmud.Catalog
/-! 5:10:1–2. Of the three groups, the third stays where it is. Rabbi La reconciles the two readings: they are kept apart on the tray and burned together on the altar. -/
namespace Talmud.FatsOnTrayAndAltar
open Catalog

def paragraph1 : List String := ["משנה:", "קְרָעוֹ", "וְהוֹצִיא", "אֲת", "אֵימוּרָיו", "נְתָנוֹ", "בַמָּגִס", "וְהִקְטִירָם", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ.", "יָצָאת", "כַּת", "הָרִאשׁוֹנָה", "וְיָשְׁבָה", "לָהּ", "בְּהַר", "הַבַּיִת.", "שְׁנִיָּה", "בַחֵיל.", "הַשְּׁלִישִׁית", "בִּמְקוֹמָהּ", "עוֹמֶדֶת.", "חָשֵׁיכָה", "יָצְאוּ", "וְצָלוּ", "אֶת", "פִּסְחֵיהֶן:"]
def paragraph2 : List String := ["הלכה:", "כָּתוּב", "וְהִזָּה", "מִמֶּנּוּ.", "מִכּוּלּוֹ.", "אָמַר", "רִבִּי", "אַבּוּנָא.", "וּבִלְבַד", "מִזֶּבַח", "שָׁלֵם.", "כְּתוּב", "וְהִקְטִירוּ", "אֹתוֹ.", "וְהִקְטִירוֹ.", "וְהִקְטִירָם.", "מַה", "תַלְמוּד", "לוֹמַר", "וְהִקְטִירוּ", "אֹתוֹ.", "הַכָּשֵׁר", "וְלֹא", "הַפָּסוּל.", "וְהִקְטִירוֹ.", "שֶׁלֹּא", "יְעָרֵב", "חֲלָבִים", "בַּחֲלָבִים.", "וְהִקְטִירָם.", "כּוּלָּם", "כְּאַחַת.", "הָכָא", "אַתָּ", "מַר.", "וְהִקְטִירוֹ.", "שֶׁלֹּא", "יְעָרֵב", "חֲלָבִים", "בַּחֲלָבִים.", "וְהָכָא", "אַתָּ", "מַר.", "הִקְטִירָן.", "כּוּלָּן", "כְּאַחַת.", "אָמַר", "רִבִּי", "לָא.", "כָּאן", "בְּמַגִּס.", "וְכָאן", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ."]

def words : List String := paragraph1 ++ paragraph2
abbrev mixed (onAltar sameOffering : Bool) := onAltar || sameOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 75).take 2 = ["רִבִּי", "לָא."]) else
  false

theorem textualCase (g s : Nat) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 11).take 9 = ["יָצָאת", "כַּת", "הָרִאשׁוֹנָה", "וְיָשְׁבָה", "לָהּ", "בְּהַר", "הַבַּיִת.", "שְׁנִיָּה", "בַחֵיל."]) ∧
    (g = 3 → s = 1 → g - s = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 77).take 6 = ["כָּאן", "בְּמַגִּס.", "וְכָאן", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ."]) ∧
    (mixed a false = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FatsOnTrayAndAltar
