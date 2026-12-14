import VerifiedTalmud.Catalog
/-! 1:1:24. The flags mark an anointed priest and one who officiates in the Tent of Meeting, whose son serves in his stead. The priest anointed for war does not officiate there, so he does not bring it. “Before, the Eternal was with him”: in the days of Zimri Phinehas protested, in the days of the concubine at Gibeah he did not. Rebbi Yose here is left unnamed, as the JT Yose and the father of Eleazar are not settled. -/
namespace Talmud.PinchasAndTheAnointedForWar
open Catalog

def words : List String := ["יָכוֹל", "יְהֵא", "מְשׁוּחַ", "מִלְחָמָה", "מֵבִיא", "עֲשִׂירִית", "הָאֵיפָה.", "תַּלְמוּד", "לוֹמַר", "תַּחְתָּיו", "מִבָּנָיו.", "אֵת", "שֶׁבְּנוֹ", "עוֹבֵד", "תַּחְתָּיו", "[מֵבִיא", "עֲשִׂירִית", "הָאֵיפָה.]", "יָצָא", "מְשׁוּחַ", "מִלְחָמָה", "שֶׁאֵין", "בְּנוֹ", "עוֹבֵד", "תַּחְתָּיו.", "וּמְנַיִין", "לִמְשׁוּחַ", "מִלְחָמָה", "שֶׁאֵין", "בְּנוֹ", "עוֹבֵד", "תַּחְתָּיו.", "תַּלְמוּד", "לוֹמַר", "שִׁבְעַת", "יָמִׄים", "יִלְבָּשָׁם", "הַכֹּהֵן", "תַּחְתָּיו", "מִבָּנָיו.", "אֶת", "שֶׁהוּא", "בָא", "אֶל", "אוֹהֶל", "מוֹעֵד", "לְשָׁרֵת", "בַּקּוֹדֶשׁ", "בְּנוֹ", "עוֹמֵד", "תַּחְתָּיו.", "יָצָא", "מְשׁוּחַ", "מִלְחָמָה", "שֶׁאֵינוֹ", "בָא", "אֶל", "אֹהֶל", "מוֹעֵד", "לְשָׁרֵת", "בַּקּוֹדֶשׁ.", "וּמְנַיִין", "שֶׁהוּא", "מִתְמַנֶּה", "לִהְיוֹת", "כֹּהֵן", "גָּדוֹל.", "[שֶׁנֶּאֱמַר]", "וּפִינְחָס", "בֶּן", "אֶלְעָזָׄר", "נָגִיד", "הָיָה", "עֲלֵיהֶם", "לְפָנִים", "יְי", "עִמּוֹ.", "רִבִּי", "יוֹסֵי", "כַּד", "הֲוָה", "בָעֵי", "מְקַנְטְּרֵהּ", "לְרִבִּי", "לָעְזָר", "בֵּירִבִּי", "יּוֹסֵי", "הֲוָה", "אֲמַר", "לֵיהּ.", "לְפָנִים", "עִמּוֹ.", "לְפָנִים", "עִמּוֹ.", "בִּימֵי", "זִמְרִי", "מִיחָה.", "בִימֵי", "פִילֶגֶשׁ", "בְּגִבְעָה", "לֹא", "מִיחָה."]

abbrev bringsTenth (anointed officiatesInTent : Bool) : Bool := anointed && officiatesInTent
abbrev alwaysProtested (inZimriDays inGibeaDays : Bool) : Bool := inZimriDays && inGibeaDays

def inPassage (p : Person) : Bool :=
  if p = «pinchas» then decide ((words.drop 68).take 1 = ["וּפִינְחָס"]) else
  if p = «zimri» then decide ((words.drop 95).take 1 = ["זִמְרִי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «pinchas» = true ∧
     inPassage «zimri» = true ∧
     (words.drop 18).take 6 = ["יָצָא", "מְשׁוּחַ", "מִלְחָמָה", "שֶׁאֵין", "בְּנוֹ", "עוֹבֵד"]) ∧
    (bringsTenth true false = false ∧ bringsTenth a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «pinchas» = true ∧
     inPassage «zimri» = true ∧
     (words.drop 97).take 4 = ["בִימֵי", "פִילֶגֶשׁ", "בְּגִבְעָה", "לֹא"]) ∧
    (alwaysProtested true false = false ∧ alwaysProtested true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PinchasAndTheAnointedForWar
