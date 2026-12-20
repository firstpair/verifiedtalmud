import VerifiedTalmud.Catalog
import VerifiedTalmud.WaivedWarning
/-! 2:6:1. Test only the two necessary conditions in the text. Evaluate the union as of the event and require that the act would render the woman forbidden to her husband. Use Yannai’s starting point that waiver is possible and reuse the warning rule from Sanhedrin. Compare the two proposed treatments of divorce. A renewed warning settles this particular difference. -/
namespace Talmud.AWarningAcrossTwoMarriages
open Catalog

def words : List String := ["משנה:", "הַכֹּל", "שָׁוִין", "שֶׁאֵינוֹ", "מַתְנֶה", "עִמָּהּ", "קוֹדֶם", "לְשֶׁנִּתְאָרָסָה", "וְלֹא", "מִשֶּׁנִּתְגָּרְשָׁה.", "נִסְתְּרָה", "לְאַחַר", "וְנִיטְמֵאת", "וְאַחַר", "כָּךְ", "הֶחֱזִירָהּ", "לֹא", "הָיָה", "מַתְנֶה", "עִמָּהּ.", "זֶה", "הַכְּלָל.", "כָּל", "שֶׁתִּיבָּעֵל", "וְלֹא", "הָיְתָה", "אֲסוּרָה", "לוֹ", "לֹא", "הָיָה", "מַתְנֶה", "עִמָּהּ."]
def context2s6p2 : List String := ["הלכה:", "הַכֹּל", "שָׁוִין", "שֶׁאֵין", "מַתְנֶה", "עִמָּהּ", "קוֹדֶם", "שֶׁנִּתְאָרָסָה", "וְלֹא", "מִשֶּׁנִּתְגָּרְשָׁה", "כול׳.", "אָמַר", "רִבִּי", "יַנַּאי.", "פְּשִׁיטָא", "שֶׁאָדָם", "מוֹחֵל", "עַל", "קִיּנּוּיוֹ.", "גֵּירַשׁ", "כְּמִי", "שֶׁמָּחַל.", "הֵיךְ", "עֲבִידָא.", "קִינֵּא", "לָהּ", "וְנִתְגָּרְשָׁה", "וְהֶחֱזִירָהּ", "וְנִסְתְּרָה.", "אִין", "תֵּימַר.", "גֵּירַשׁ", "כְּמִי", "שֶׁמָּחַל.", "צָרִיךְ", "לְקַנּוֹת", "לָהּ", "פַּעַם", "שְׁנִיָיה.", "אִין", "תֵּימַר.", "גֵּירַשׁ", "כְּמִי", "שֶׁלֹּא", "מָחַל.", "אֵין", "צָרִיךְ", "לְקַנּוֹת", "לָהּ", "פַּעַם", "שְׁנִיָיה.", "אֲבָל", "אִם", "קִינֵּא", "לָהּ", "וְנִסְתְּרָה", "וְיָדַע", "בָּהּ.", "וְגֵירְשָׁהּ", "וְהֶחֱזִירָהּ", "וְנִסְתְּרָה.", "שָׁתָת", "וְלֹא", "בָדְקוּ", "אוֹתָהּ", "הַמַּיִם", "טְהוֹרָה", "הִיא.", "אִי", "מֵאַחַר", "שֶׁאֵין", "הַמַּיִם", "בּוֹדְקִין", "אֶת", "הָאִשָּׁה", "שֶׁהִיא", "אֲסוּרָה", "לְבֵיתָהּ", "טְמֵיאָה", "הִיא."]


def included (inUnion forbids : Bool) := inUnion && forbids
def survives (warned divorceAsWaiver renewed : Bool) :=
  WaivedWarning.inForce warned divorceAsWaiver || renewed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((context2s6p2.drop 11).take 3 = ["אָמַר", "רִבִּי", "יַנַּאי."]) else
  false

theorem gapBetweenUnions (u f : Bool) :
    ((words.drop 6).take 4 = ["קוֹדֶם", "לְשֶׁנִּתְאָרָסָה", "וְלֹא", "מִשֶּׁנִּתְגָּרְשָׁה."] ∧
     (words.drop 13).take 7 = ["וְאַחַר", "כָּךְ", "הֶחֱזִירָהּ", "לֹא", "הָיָה", "מַתְנֶה", "עִמָּהּ."] ∧
     (words.drop 22).take 10 = ["כָּל", "שֶׁתִּיבָּעֵל", "וְלֹא", "הָיְתָה", "אֲסוּרָה", "לוֹ", "לֹא", "הָיָה", "מַתְנֶה", "עִמָּהּ."]) ∧
    (included false f = false ∧ included u false = false ∧ (included u f = true ↔ u = true ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases f <;> decide

theorem secondWarning (w r : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (context2s6p2.drop 19).take 3 = ["גֵּירַשׁ", "כְּמִי", "שֶׁמָּחַל."] ∧
     (context2s6p2.drop 34).take 5 = ["צָרִיךְ", "לְקַנּוֹת", "לָהּ", "פַּעַם", "שְׁנִיָיה."] ∧
     (words.drop 8).take 2 = ["וְלֹא", "מִשֶּׁנִּתְגָּרְשָׁה."] ∧
     (words.drop 13).take 7 = ["וְאַחַר", "כָּךְ", "הֶחֱזִירָהּ", "לֹא", "הָיָה", "מַתְנֶה", "עִמָּהּ."]) ∧
    (survives w true r ≠ survives w false r ↔ w = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

end Talmud.AWarningAcrossTwoMarriages
