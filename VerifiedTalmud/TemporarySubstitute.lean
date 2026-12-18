import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TemporarySubstitute
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 3:2:29–30.
MODELING: Distinguish actual temporary service from later eligibility after the original priest returns. After substitution ends, compare the printed Hebrew פסולה in Rabbi Yohanan's ruling with the bracketed English alternative of validity. Both retain the separate exclusions from office. -/

def status (returned : Prop) (served : Prop) (high : Prop) (ordinary : Prop) := returned ∧ served → ¬high ∧ ¬ordinary

def subsequent (p : Person) (returned : Prop) (served : Prop) (valid : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (returned ∧ served → ¬valid)

def alternate (returned : Prop) (served : Prop) (valid : Prop) := returned ∧ served → valid

def attribution29 : List String := ["מַתְקִינִין", "לוֹ", "כֹהֵן", "אַחֵר", "תַּחְתָּיו", "שֶׁמָּא", "יֶאֱרַע", "בּוֹ", "פְסוּל.", "מַה.", "מְיַיחֲדִין", "לֵיהּ", "עִימֵּיהּ.", "אָמַר", "רִבִּי", "חַגַּי.", "מֹשֶׁה.", "דִּינּוּן", "מְיַיחֲדִין", "לֵיהּ", "עִימֵּיהּ", "דּוּ", "קְטִיל", "לֵיהּ.", "אוֹתוֹ.", "אֶחָד", "מוֹשְׁחִין", "וְאֵין", "מוֹשְׁחִין", "שְׁנַיִם.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "מִפְּנֵי", "הָאֵיבָה."]
def attribution30 : List String := ["עָבַר", "זֶה", "וְשִׁימֵּשׁ", "זֶה.", "הָרִאשׁוֹן", "כָּל", "קְדוּשַּׁת", "כְּהוּנָּה", "עָלָיו.", "הַשֵּׁינִי", "אֵינוֹ", "כָשֵׁר", "לֹא", "לְכֹהֵן", "גָּדוֹל", "וְלֹא", "לְכֹהֵן", "הֶדְיוֹט.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "עָבַר", "וְעָבַד", "עֲבוֹדָתוֹ", "פְסוּלָה.", "עֲבוֹדָתוֹ", "מִשֶּׁל", "מִי.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "מַעֲשֶׂה", "בְּבֶן", "אִלֵּם", "בְּצִיפֹּרִים", "שֶׁאִירַע", "קֶרִי", "בְכֹהֵן", "גָּדוֹל", "בְּיוֹם", "הַכִּיפּוּרִים", "וְנִכְנַס", "בֶּן", "אִלֵּם", "וְשִׁימֵּשׁ", "תַּחְתָּיו.", "יָצָא", "וְאָמַר", "לַמֶּלֶךְ.", "פָּר", "וְאַיִל", "הַקְּרֵיבִים", "הַיּוֹם", "מִשֶׁלְּמִי", "הֵן", "קְרֵיבִין.", "מִשֶּׁלּוֹ", "אוֹ", "מִשֵׁלְּכֹהֵן", "גָּדוֹל.", "וְיָדַע", "הַמֶּלֶךְ", "מָהוּ", "שׁוֹאֲלוֹ.", "אָמַר", "לוֹ.", "לֹא", "דַּיֶיךָּ", "שֶׁשִּׁימַּשְׁתָּ", "שָׁעָה", "אַחַת", "לִפְנֵי", "מִי", "שֶׁאָמַר", "וְהָיָה", "הָעוֹלָם.", "וְיָדַע", "בֶּן", "אִלֵּם", "שֶׁהוּסַּע", "מִכְּהוּנָּה", "גְּדוֹלָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((attribution29.drop 14).take 2 = ["רִבִּי", "חַגַּי."]) else
  if p = «moses» then decide ((attribution29.drop 16).take 1 = ["מֹשֶׁה."]) else
  if p = «ben-illem» then decide ((attribution30.drop 32).take 3 = ["בְּבֶן", "אִלֵּם", "בְּצִיפֹּרִים"]) else
  false

theorem noResidualOffice (returned : Prop) (served : Prop) (high : Prop) (ordinary : Prop) (valid : Prop) : (participant «rabbi-haggai» = true ∧
     participant «moses» = true ∧
     participant «ben-illem» = true) ∧
    (status returned served high ordinary → subsequent «rabbi-yochanan-b-napacha» returned served valid → returned → served → ¬(high ∨ ordinary ∨ valid)) := by
  refine ⟨by decide, ?_⟩
  unfold status subsequent at *
  grind

theorem effectOfTheVariant (returned : Prop) (served : Prop) (high : Prop) (ordinary : Prop) (valid : Prop) : (participant «rabbi-haggai» = true ∧
     participant «moses» = true ∧
     participant «ben-illem» = true) ∧
    (returned → served → status returned served high ordinary → alternate returned served valid → ¬subsequent «rabbi-yochanan-b-napacha» returned served valid ∧ valid ∧ ¬high ∧ ¬ordinary) := by
  refine ⟨by decide, ?_⟩
  unfold status subsequent alternate at *
  grind

end Talmud.TemporarySubstitute
