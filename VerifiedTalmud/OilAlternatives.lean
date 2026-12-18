import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OilAlternatives
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 11:4:7.
MODELING: Abun bar Hiyya considers opposed classifications of the oil residue. Isolate the stated deficit and excess objections before the alternate report. -/

def errorCase (p : Person) (required returned : Prop) :=
 p=«rebbi-abun-b-rebbi-hiyya» ∧ ((required ∧ ¬returned) ∨ (¬required ∧ returned))

def attribution7 : List String := ["אָמַר", "רִבִּי", "הוֹשַׁעְיָה", "לֹא", "שָׁנוּ", "אֶלָּא", "בַּקֳּדָשִׁים", "שֶׁיֵּשׁ", "לָהֶן", "מַתִּירִין.", "אֲבָל", "בַּקֳּדָשִים", "שֶׁאֵין", "לָהֶן", "מַתִּירִין", "אֲפִילוּ", "כָּל", "שֶׁהוּא", "צָרִיךְ", "לְהַחֲזִיר.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בָּעֵי.", "הָדֵין", "לוֹג", "שֶׁמֶן", "שֶׁל", "מְצוֹרָע", "צָרִיךְ", "לְהַחֲזִיר", "אוֹ", "אֵינוֹ", "צָרִיךְ", "לְהַחֲזִיר.", "אִין", "תֵּימַר", "צָרִיךְ", "לְהַחֲזִיר", "וְלֹא", "הֶחֱזִיר", "עוֹבֵר", "מִשּׁוּם", "חִסָּרוֹן.", "אִין", "תֵּימַר", "אֵינוֹ", "צָרִיךְ", "לְהַחֲזִיר", "וְהֶחֱזִיר", "עוֹבֵר", "מִשּׁוּם", "יִתָּרוֹן.", "רִבִּי", "חִינְנָא", "לֹא", "אָמַר", "כֵּן", "אֶלָּא", "אָמַר", "רַב", "הוֹשַׁעְיָה", "לֹא", "שָׁנוּ", "אֶלָּא", "בַּקֳּדָשִים", "שֶׁיֵּשׁ", "לָהֶן", "מַתִּירִין.", "אֲבָל", "בַּקֳּדָשִים", "שֶׁאֵין", "לָהֶן", "מַתִּירִין", "אֲפִילוּ", "כָּל", "שֶׁהוּא", "צָרִיךְ", "לְהַחֲזִיר.", "וְהָדֵין", "לוֹג", "שֶׁמֶן", "שֶׁל", "מְצוֹרָע", "לֹא", "כַקֳּדָשִים", "שֶׁיֵּשׁ", "לָהֶן", "מַתִּירִין", "הֵן", "וְתֵימַר", "צָרִיךְ", "לְהַחֲזִיר.", "הָדָא", "אָמְרָה", "צָרִיךְ", "לְהַחֲזִיר", "וְלֹא", "הֶחֱזִיר", "עוֹבֵר", "מִשּׁוּם", "חִסָּרוֹן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((attribution7.drop 1).take 2 = ["רִבִּי", "הוֹשַׁעְיָה"]) else
  if p = «hinena-oil-remnants» then decide ((attribution7.drop 54).take 2 = ["רִבִּי", "חִינְנָא"]) else
  false

theorem risk (r : Prop) : (participant «rabbi-oshaya» = true ∧
     participant «hinena-oil-remnants» = true) ∧
    (errorCase «rebbi-abun-b-rebbi-hiyya» True r ∨ errorCase «rebbi-abun-b-rebbi-hiyya» False r) := by
  refine ⟨by decide, ?_⟩
  unfold errorCase at *
  grind

theorem uniqueRule (r a b : Prop) (h : ¬errorCase «rebbi-abun-b-rebbi-hiyya» a r) (k : ¬errorCase «rebbi-abun-b-rebbi-hiyya» b r) : (participant «rabbi-oshaya» = true ∧
     participant «hinena-oil-remnants» = true) ∧
    (a ↔ b) := by
  refine ⟨by decide, ?_⟩
  unfold errorCase at *
  grind

end Talmud.OilAlternatives
