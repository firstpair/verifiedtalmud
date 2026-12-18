import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MournerBurden
open Catalog
set_option autoImplicit false

def bars (h c o : Prop) := (h ∨ ¬c ∨ o)

def attribution5 : List String := ["תַּנִּי", "אִם", "רָצָה", "לְהַחֲמִיר", "עַל", "עַצְמוֹ", "אֵין", "שׁוֹמְעִין", "לוֹ.", "לָמָּה", "מִפְּנֵי", "כְבוֹדוֹ", "שֶׁל", "מֵת.", "אוֹ", "מִשּׁוּם", "שֶׁאֵין", "לוֹ", "מִי", "שֶׁיִּשָּׂא", "מַשּׂוֹאוֹ.", "מַה", "[נָפִיק]", "מִבֵּינֵיהֹן", "הָיָה", "לוֹ", "מִי", "שֶׁיִּשָּׂא", "מַשּׂוֹאוֹ.", "וְאִין", "תֵּימַר", "מִפְּנֵי", "כְבוֹדוֹ", "שֶׁל", "מֵת", "אָסוּר.", "וְאִם", "תֹּאמַר", "מִפְּנֵי", "שֶׁאֵין", "לוֹ", "מִי", "שֶׁיִּשָּׂא", "מַשּׂוֹאוֹ", "הֲרֵי", "יֵשׁ", "לוֹ", "מִי", "שֶׁיִּשָּׂא", "מַשּׂוֹאוֹ.", "וְהָתַנִּי", "פָּטוּר", "מִנְּטִילַת", "לוּלָב.", "תִּיפְתַּר", "בְּחוֹל.", "וְהָתַנִּי", "פָּטוּר", "מִתְּקִיעַת", "שׁוֹפָר.", "אִית", "לָךְ", "מֵימַר", "בְּחוֹל", "לֹא", "בְיוֹם", "טוֹב.", "אָמַר", "רִבִּי", "חֲנִינָא", "מִכֵּיוָן", "שֶׁהוּא", "זָקוּק", "לוֹ", "לְהָבִיא", "לוֹ", "אָרוֹן", "וְתַכְרִיכִין", "כְּיַי", "דְּתַנִּינָן", "תַּמָּן", "מַחְשִׁיכִין", "עַל", "הַתְּחוּם", "לְפַקֵּחַ", "עַל", "עִיסְקֵי", "הַכַּלָּה", "וְעַל", "עִיסְקֵי", "הַמֵּת", "לְהָבִיא", "לוֹ", "אָרוֹן", "וְתַכְרִיכִין", "חֲלִילִים", "וּמְקוֹנְנוֹת", "כְּמִי", "שֶׁהוּא", "נוֹשֵׂא", "מַשָּׂאוֹ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution5.drop 68).take 2 = ["רִבִּי", "חֲנִינָא"]) else
  false

theorem divide (c o : Prop) : (participant «rabbi-chanina-b-chama» = true) ∧
    ((bars True c o ∧ ¬bars False c o) ↔ c ∧ ¬o) := by
  refine ⟨by decide, ?_⟩
  unfold bars at *
  grind

theorem provision (h c : Prop) (x : bars h c False) : (participant «rabbi-chanina-b-chama» = true) ∧
    (¬bars h True False ↔ ¬h ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  unfold bars at *
  grind

end Talmud.MournerBurden
