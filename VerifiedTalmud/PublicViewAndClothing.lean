import VerifiedTalmud.Catalog
/-! 1:6:1, 1:6:2. Read the general permission together with the specific exception for her own attendants of either sex. Other spectators are within the general wording. According to the explanation the change described in the mishnah does not apply if the replacement garments would be becoming. Test only the instruction about changing from white. -/
namespace Talmud.PublicViewAndClothing
open Catalog

def paragraph1 : List String := ["משנה:", "הָיְתָה", "מְכוּסָּה", "בִלְבָנִים", "מְכַסָּהּ", "בִּשְׁחוֹרִים.", "הָיוּ", "עָלֶיהָ", "כְלֵי", "זָהָב", "וְקַטֶלָּיוֹת", "נְזָמִים", "וְטַבָּעוֹת", "מַעֲבִירָם", "מִמֶּנָּהּ", "כְּדֵי", "לְנַוְולָהּ", "וְאַחַר", "כָּךְ", "מֵבִיא", "חֶבֶל", "מִצְרִי", "וְקוֹשְׁרוּ", "מִמַּעֲלָה", "מִדַּדֶּיהָ", "וְכָל", "הָרוֹצֶה", "לִרְאוֹת", "בָּא", "וְרוֹאֶה", "חוּץ", "מֵעֲבָדֶיהָ", "וְשִׁפְחוֹתֶיהָ", "מִפְּנֵי", "שֶׁלִּיבָּהּ", "גַּס", "בָּהֶן.", "וְכָל", "הַנָּשִׁים", "מוּתָּרוֹת", "לִרְאוֹתָהּ", "שֶׁנֶּאֱמַר", "וְנִוַּסְּרוּ", "כָּל", "הַנָּשִׁים", "וְלֹא", "תַעֲשֶׂינָה", "כְּזִמַּתְכֶינָה."]
def paragraph2 : List String := ["הלכה:", "הָיְתָה", "מְכוּסָּה", "בִלְבָנִים", "וכו׳.", "מַתְנִיתִין", "בְּשֶׁאֵינָן", "נָאִין", "לָהּ.", "אֲבָל", "אִם", "הָיוּ", "נָאִין", "לָהּ", "לא", "בְדָא."]

def words : List String := paragraph1 ++ paragraph2
def mayView (ownServant _woman : Bool) := !ownServant
def change (white blackBecoming : Bool) := white && !blackBecoming

theorem attendants (w : Bool) :
    ((words.drop 30).take 3 = ["חוּץ", "מֵעֲבָדֶיהָ", "וְשִׁפְחוֹתֶיהָ"] ∧
     (words.drop 37).take 4 = ["וְכָל", "הַנָּשִׁים", "מוּתָּרוֹת", "לִרְאוֹתָהּ"]) ∧
    (mayView true w = false ∧ mayView false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem limit (white : Bool) :
    ((words.drop 57).take 7 = ["אֲבָל", "אִם", "הָיוּ", "נָאִין", "לָהּ", "לא", "בְדָא."]) ∧
    (change white true = false ∧ change white false = white) := by
  refine ⟨by decide, ?_⟩
  cases white <;> decide

end Talmud.PublicViewAndClothing
