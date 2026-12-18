import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GoldRationales
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 7:3:2.
MODELING: Separate Simon’s account of self-display and Levi’s accuser analogy. Probe logical independence without positing a ruling on other clothing. -/

def display (p : Person) (ostentation : Prop) := p=«rabbi-simon» ∧ ostentation

def accuser (p : Person) (accusing : Prop) := p=«rabbi-levi» ∧ accusing

def attribution2 : List String := ["הלכה:", "מִפְּנֵי", "מַה", "כֹּהֵן", "גָּדוֹל", "מְשַׁמֵּשׁ", "בִּשְׁמוֹנָה", "כֵלִים.", "רִבִּי", "חֲנַנְיָה", "חֲבֵרוֹן", "דְּרַבָּנִן", "אָמַר.", "כְּנֶגֶד", "הַמִּילָה", "שֶׁהִיא", "לִשְׁמוֹנֶה", "יָמִים.", "עַל", "שֵׁם", "בְּרִיתִי", "הָיְתָה", "אִתּוֹ.", "מִפְּנֵי", "מַה", "אֵינוֹ", "מְשַׁמֵּשׁ", "בְּבִגְדֵי", "זָהָב.", "מִפְּנֵי", "הַגַּאֲוָה.", "אָמַר", "רִבִּי", "סִימוֹן.", "עַל", "שֵׁם", "אַל", "תִּתְהַדַּר", "לִפְנֵי", "מֶלֶךְ.", "אָמַר", "רִבִּי", "לֵוִי.", "שֶׁאֵין", "קַטֵּיגוֹר", "נַעֲשֶׂה", "סֻנֵיגוֹר.", "אֶתְמוֹל", "כָּתוּב", "בָּהֶם", "וַיַּעֲשׂוּ", "לָהֶם", "אֱלֹהֵי", "זָהָב.", "וְעַכְשָׁיו", "הוּא", "עוֹמֵד", "וּמְשַׁמֵּשׁ", "בְּבִגְדֵי", "זָהָב."]

def participant (p : Person) : Bool :=
  if p = «rebbi-hananiah-the-colleague-of-the-rabbis» then decide ((attribution2.drop 8).take 4 = ["רִבִּי", "חֲנַנְיָה", "חֲבֵרוֹן", "דְּרַבָּנִן"]) else
  false

theorem jointForce (ostentation : Prop) (accusing : Prop) : (participant «rebbi-hananiah-the-colleague-of-the-rabbis» = true) ∧
    (display «rabbi-simon» ostentation ∧ accuser «rabbi-levi» accusing ↔ ostentation ∧ accusing) := by
  refine ⟨by decide, ?_⟩
  unfold display accuser at *
  grind

theorem removingDisplay (accusing : Prop) : (participant «rebbi-hananiah-the-colleague-of-the-rabbis» = true) ∧
    (accusing → ¬display «rabbi-simon» False ∧ accuser «rabbi-levi» accusing) := by
  refine ⟨by decide, ?_⟩
  unfold display accuser at *
  grind

end Talmud.GoldRationales
