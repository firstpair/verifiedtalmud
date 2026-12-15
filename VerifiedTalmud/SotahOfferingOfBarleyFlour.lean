import VerifiedTalmud.Catalog
/-! 2:1:1–2. The first flag marks the sotah’s offering, the second the ‘omer; all other flour offerings come from wheat. Rabban Gamliel of the mishna is taken to be Rabban Gamliel of Yavneh. The first flag marks the verse putting the bitter water in the priest’s hand, the second the mishna’s reason of tiring her. The verse shows the purpose is to inspire fear. -/
namespace Talmud.SotahOfferingOfBarleyFlour
open Catalog

def paragraph1 : List String := ["משנה:", "הָיָה", "מֵבִיא", "אֶת", "מִנְחָתָהּ", "בִּכְפִיפָה", "מִצְרִית", "וְנוֹתְנָהּ", "עַל", "יָדֶיהָ", "כְּדֵי", "לְיַיגְּעָהּ.", "כָּל", "הַמְּנָחוֹת", "תְּחִילָּתָן", "וְסוֹפָן", "בִּכְלֵי", "שָׁרֵת.", "וְזוֹ", "תְחִילָּתָהּ", "בִּכְפִיפָה", "מִצְרִית", "וְסוֹפָהּ", "בִּכְלֵי", "שָׁרֵת.", "כָּל", "הַמְּנָחוֹת", "טְעוּנוֹת", "שֶׁמֶן", "וּלְבוֹנָה", "וְזוֹ", "אֵינָהּ", "טְעוּנה", "לֹא", "שֶׁמֶן", "וְלֹא", "לְבוֹנָה.", "כָּל", "הַמְּנָחוֹת", "בָּאוֹת", "מִן", "הַחִטִּים", "וְזוֹ", "אֵינָהּ", "בָּאָה", "אָלָּא", "מִן", "הַשְּׂעוֹרִים.", "מִנְחַת", "הָעוֹמֶר", "אַף", "עַל", "פִּי", "שֶׁהִיא", "בָאָה", "מִן", "הַשְּׂעוֹרִים", "הִיא", "בָאָה", "גֶרֶשׂ", "וְזוֹ", "הָיְתָה", "בָאָה", "קֶמַח.", "רַבָּן", "גַּמְלִיאֵל", "אוֹמֵר", "כְּשֵׁם", "שֶׁמַּעֲשֶׂיהָ", "מַעֲשֵׂה", "בְהֵמָה", "כָּךְ", "קָרְבָּנָהּ", "מַאֲכַל", "בְּהֵמָה."]
def paragraph2 : List String := ["הלכה:", "הָיָה", "מֵבִיא", "אֶת", "מִנְחָתָהּ", "כול׳.", "כְּתִיב", "וּבְיַד", "הַכֹּהֵן", "יִהְיוּ", "מֵי", "הַמָּרִים", "הַמְאָרְרִים.", "מֵעַתָּה", "כְדֵי", "לְיַיגְּעָהּ.", "אֶלָּא", "כְדֵי", "לְהַטִּיל", "אֵימָה", "עָלֶיהָ."]

def words : List String := paragraph1 ++ paragraph2
abbrev fromBarley (isSotah isOmer : Bool) : Bool := isSotah || isOmer
abbrev basketForFear (verseBitterWaterInHand toTire : Bool) : Bool := verseBitterWaterInHand || !toTire

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 64).take 3 = ["רַבָּן", "גַּמְלִיאֵל", "אוֹמֵר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 43).take 4 = ["אֵינָהּ", "בָּאָה", "אָלָּא", "מִן"]) ∧
    (fromBarley true o = true ∧ fromBarley false o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 88).take 2 = ["מֵעַתָּה", "כְדֵי"]) ∧
    (basketForFear true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SotahOfferingOfBarleyFlour
