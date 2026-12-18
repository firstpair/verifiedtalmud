import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DraggingPouches
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:5:12.
MODELING: Test the apparent counterexample to Abba bar Mamal's position about soft hides. Large pouches normally dragged supply a suggested exception. Hard hides remain open. -/

def soft (p : Person) (lifted : Prop) := p=«rebbi-abba-b-rebbi-mamal» ∧ lifted

def exception (lifted : Prop) (dragged : Prop) (customary : Prop) := lifted ∨ (customary ∧ dragged)

def attribution12 : List String := ["רִבִּי", "יוֹחָנָן", "בָּעֵי.", "הַמְּטַלְטְלִין", "מָהוּ", "שֶׁיִּקָּנוּ", "בִּגְרִירָה.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל.", "מַה", "צְרִיכָה", "לֵיהּ.", "בְּעוֹרוֹת", "הַקָּשִׁים.", "אֲבָל", "בְּעוֹרוֹת", "הָרַכִּים", "לֹא", "קָנָה", "עַד", "שֶׁיַּגְבִּיהַּ.", "מַתְנִיתָא", "פְלִיגָא", "עַל", "רִבִּי", "בָּא", "בַּר", "מָמָל.", "הַגוֹנֵב", "כִּיסּוֹ", "שֶׁלַּחֲבֵירוֹ", "וְהוֹצִיאוֹ", "בַּשַׁבָּת", "חַיָיב.", "שֶׁכְּבָר", "נִתְחַיֵיב", "בִּגְנֵיבָתוֹ", "שֶׁלְּכִיס", "עַד", "שֶׁלֹּא", "קִידְּשָׁה", "עָלָיו", "הַשַּׁבָּת.", "אֲבָל", "אִם", "הָיָה", "גוֹרֵר", "בּוֹ", "וְיוֹצֵא", "פָטוּר.", "מִפְּנֵי", "שֶׁחָלָה", "עָלָיו", "מִיתָה", "וְתַשְׁלוּמִין", "כְּאַחַת.", "הָא", "אִם", "לֹא", "חָלָה", "עָלָיו", "מִיתָה", "וְתַשְׁלוּמִין", "כְּאַחַת", "חַיָיב.", "אָמַר", "רִבִּי", "מַתַּנְיָיה.", "תִּיפְתָּר", "בְּאִילֵּין", "כִּיסַּיָיא", "רַבְרְבָיָיא", "דְּאוֹרְחֵיהוֹן", "מִתְגְּרָרָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution12.drop 0).take 3 = ["רִבִּי", "יוֹחָנָן", "בָּעֵי."]) else
  if p = «rebbi-mattaniah» then decide ((attribution12.drop 69).take 2 = ["רִבִּי", "מַתַּנְיָיה."]) else
  false

theorem separatingAct (lifted : Prop) (dragged : Prop) (customary : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-mattaniah» = true) ∧
    (exception lifted dragged customary ∧ ¬soft «rebbi-abba-b-rebbi-mamal» lifted ↔ customary ∧ dragged ∧ ¬lifted) := by
  refine ⟨by decide, ?_⟩
  unfold soft exception at *
  grind

theorem limitsOfEvidence (lifted : Prop) (customary : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-mattaniah» = true) ∧
    (soft «rebbi-abba-b-rebbi-mamal» lifted → exception lifted True customary ∧ exception lifted False customary) := by
  refine ⟨by decide, ?_⟩
  unfold soft exception at *
  grind

end Talmud.DraggingPouches
