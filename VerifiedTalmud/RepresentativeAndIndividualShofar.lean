import VerifiedTalmud.Catalog
/-! 4:10:1. For the comparison of individual performance with Rabban Gamliel’s view, the practical difference is a listener relying entirely on the congregation’s representative. Assuming an effective act by the representative, Rabban Gamliel’s rule covers every eligible listener independently of personal performance. -/
namespace Talmud.RepresentativeAndIndividualShofar
open Catalog

def words : List String := ["משנה:", "סֵדֶר", "תְּקִיעוֹת", "שָׁלשׁ", "שֶׁל", "שָׁלשׁ", "שָׁלשׁ.", "שִׁעוּר", "תְּקִיעָה", "כְּדֵי", "שָׁלשׁ", "תְּרוּעוֹת.", "שִׁעוּר", "תְּרוּעָה", "כְּדֵי", "שָׁלשׁ", "יְבָבוֹת.", "תָּקַע", "בָּרִאשׁוֹנָה", "וּמָשַׁךְ", "בַּשְּׁנִיָיה", "כִשְׁתַּיִם", "אֵין", "בְּיָדוֹ", "אֶלָּא", "אֶחָת.", "מִי", "שֶׁבֵּירַךְ", "וְאַחַר", "כָּךְ", "נִתְמַנָּה", "לוֹ", "שׁוֹפָר", "תּוֹקֵעַ", "וּמֵרִיעַ", "וְתוֹקֵעַ", "שָׁלֹש", "פְּעָמִים.", "כְּשֵׁם", "שֶׁשְּׁלִיחַ", "צִבּוּר", "חַיָיב", "כָּךְ", "כָּל", "יָחִיד", "וְיָחִיד", "חַיָיב.", "רַבָּן", "גַּמְלִיאֵל", "אוֹמֵר", "שְׁלִיחַ", "צִבּוּר", "מוֹצִיא", "אֶת", "הָרַבִּים", "יְדֵי", "חוֹבָתָן:"]

def fulfilled (gamliel personal representative : Bool) := personal || (gamliel && representative)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 47).take 2 = ["רַבָּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (p r : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 38).take 9 = ["כְּשֵׁם", "שֶׁשְּׁלִיחַ", "צִבּוּר", "חַיָיב", "כָּךְ", "כָּל", "יָחִיד", "וְיָחִיד", "חַיָיב."] ∧
     (words.drop 50).take 7 = ["שְׁלִיחַ", "צִבּוּר", "מוֹצִיא", "אֶת", "הָרַבִּים", "יְדֵי", "חוֹבָתָן:"]) ∧
    (fulfilled true p r ≠ fulfilled false p r ↔ p = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 50).take 7 = ["שְׁלִיחַ", "צִבּוּר", "מוֹצִיא", "אֶת", "הָרַבִּים", "יְדֵי", "חוֹבָתָן:"]) ∧
    (fulfilled true p true = true ∧ fulfilled false p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RepresentativeAndIndividualShofar
