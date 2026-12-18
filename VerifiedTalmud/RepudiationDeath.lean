import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RepudiationDeath
open Catalog
set_option autoImplicit false

def caseFit (p : Person) (r d f : Prop) := p=«rebbi-abba-mari» ∧ (¬r ∧ (d ∨ f))

def attribution3 : List String := ["אָמַר", "רִבִּי", "יוּדָן", "אָבוֹי", "דְּרִבִּי", "מַתָּנְיָת.", "תִּיפְתָּר", "שֶׁמֵּתוּ", "וְלֹא", "מֵיאֵנוּ.", "דְּמַתְנִיתָא.", "כָּל", "הַיְּכוֹלָה", "לְמָאֵן", "וְלֹא", "מֵיאֵינָה", "צָרָתָהּ", "חוֹלֶצֶת", "וְלֹא", "מִתְיַבֶּמֶת.", "כֵּן", "מַתְנִיתָא.", "כָּל", "הַיְּכוֹלָה", "לְמָאֵן", "וְלֹא", "מֵיאֵנָה", "וּמֵתָה", "צָרָתָהּ", "חוֹלֶצֶת", "וְלֹא", "מִתְיַיבֶּמֶת.", "אָמַר", "רִבִּי", "אַבָּא", "מָרִי.", "אֲפִילוּ", "תֵימַר", "בְּקַיֶימֶת.", "תִּיפְתָּר", "שֶׁאֵין", "שָׁם", "יָבָם", "אַחֵר", "אֶלָּא", "אָבִיהָ."]

def participant (p : Person) : Bool :=
  if p = «rebbi-yudan-the-father-of-rebbi-mattaniah1» then decide ((attribution3.drop 1).take 5 = ["רִבִּי", "יוּדָן", "אָבוֹי", "דְּרִבִּי", "מַתָּנְיָת."]) else
  if p = «rebbi-mattaniah» then decide ((attribution3.drop 4).take 2 = ["דְּרִבִּי", "מַתָּנְיָת."]) else
  false

theorem alive (r f : Prop) : (participant «rebbi-yudan-the-father-of-rebbi-mattaniah1» = true ∧
     participant «rebbi-mattaniah» = true) ∧
    (caseFit «rebbi-abba-mari» r False f ↔ ¬r ∧ f) := by
  refine ⟨by decide, ?_⟩
  unfold caseFit at *
  grind

theorem necessary (r d f : Prop) (x : caseFit «rebbi-abba-mari» r d f) (h : ¬f) : (participant «rebbi-yudan-the-father-of-rebbi-mattaniah1» = true ∧
     participant «rebbi-mattaniah» = true) ∧
    (d ∧ ¬r ∧ ¬caseFit «rebbi-abba-mari» r False f) := by
  refine ⟨by decide, ?_⟩
  unfold caseFit at *
  grind

end Talmud.RepudiationDeath
