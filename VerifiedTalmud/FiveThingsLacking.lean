import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:2:26–27. Count each listed item once. The Rabbis read the same word as including him. Rabbi Hila then explains that each reading serves its own passage. -/
namespace Talmud.FiveThingsLacking
open Catalog

def paragraph26 : List String := ["הַמָּשׁוּחַ", "בַּשֶּׁמֶן", "הַמִּשְׁחָה.", "בַּבִּנְיָין", "הָרִאשׁוֹן.", "לְמְרוּבֶּה", "בְגָדִים.", "בַּבִּנְיָין", "הָאַחֲרוֹן.", "וַאֲתַאי", "כַּיי", "דָמַר", "רִבִּי", "אִינָא", "בְשֵׁם", "רִבִּי", "אָחָא.", "חֲמִשָּׁה", "דְבָרִים", "הָיָה", "בְבֵית", "הַמִּקְדָּשׁ", "הָאַחֲרוֹן", "חָסֵר", "מְן", "הָרִאשׁוֹן.", "מַאי", "טַעֲמָא.", "עֲלוּ", "הָהָר", "וַהֲבֵאתֶם", "עֵץ", "וגו׳", "אֶכָּבְדָ", "חָסֵר", "ה׳.", "אֵלּוּ", "ה׳", "דְבָרִים", "שֶׁהָיוּ", "בֵּית", "הַמִּקְדָּשׁ", "אַחֲרוֹן", "חָסֵר", "מֵהָרִאשׁוֹן.", "וְאֵילּוּ", "הֵן.", "אֵשׁ", "וָאָרוֹן", "וְאוּרִים", "וְתוּמִּים", "וְשֶׁמֶן", "הַקּוֹדֶשׁ."]
def paragraph27 : List String := ["תַּנֵּי.", "כֹּהֵן", "מָשִׁיחַ", "מֵבִיא", "פָּר.", "אֵין", "מְרוּבֶּה", "בְגָדִים", "מֵבִיא", "פָּר.", "וּדְלֹא", "כְרִבִּי", "מֵאִיר.", "מַה", "טַעֲמֵיהּ", "דְּרִבִּי", "מֵאִיר.", "מָשִׁיחַ.", "וּמַה", "תַלְמוּד", "לוֹמַר", "כֹּהֵן.", "לְהוֹצִיא", "לִמְרוּבֶּה", "בְגָדִים.", "מַה", "טַעֲמוֹן", "דְּרַבָּנִן.", "מָשִׁיחַ.", "יָכוֹל", "זֶה", "הַמֶּלֶךְ.", "וּמַה", "תַלְמוּד", "לוֹמַר", "כֹּהֵן.", "לְרַבּוֹת", "מְרוּבֶּה", "בְגָדִים.", "הָכָא", "אַתָּ", "מַר.", "לְהוֹצִיא", "לִמְרוּבֶּה", "בְגָדִים.", "וָכָא", "אַתָּ", "מַר.", "לְרַבּוֹת", "לִמְרוּבֶּה", "בְגָדִים.", "אָמַר", "רִבִּי", "הִילָא.", "כָּל", "מִדְרַשׁ", "וּמִדְרַשׁ", "לְעִנְיָינוֹ.", "אִילּוּ", "נֶאֱמַר", "מָשִׁיחַ", "וְלֹא", "נֶאֱמַר", "כֹּהֵן.", "הָיִיתִי", "אוֹמֵר.", "עַל", "הֶעֱלֵם", "דָּבָר", "מֵבִיא", "פָר", "וְעַל", "שִׁגְּגַת", "הַמַּעֲשֶׂה", "מֵבִיא", "שָׂעִיר.", "הֲוֵי", "צוֹרֶךְ", "הוּא", "שֶׁיֹּאמַר", "כֹּהֵן.", "אוֹ", "אִילּוּ", "נֶּאֱמַר", "כֹּהֵן", "וְלֹא", "מָשִׁיחַ.", "הָיִיתִי", "אוֹמֵר.", "זֶה", "הַמֶּלֶךְ.", "אִם", "תֹּאמַר.", "בְּפָר", "קָדְמָה", "פָרָשַׁת", "מֶלֶךְ", "שֶׁיּוּטַּל", "עַל", "הֶעֱלֵם", "דָּבָר", "מֵבִיא", "פָר", "וְעַל", "שִׁגְּגַת", "הַמַּעֲשֶׂה", "מֵבִיא", "שָׂעִיר.", "הֲוֵי", "צוֹרֶךְ", "הוּא", "שֶׁיֹּאמַר", "מָשִׁיחַ", "וְצוֹרֶךְ", "הוּא", "שֶׁיֹּאמַר", "כֹּהֵן."]

def words : List String := paragraph26 ++ paragraph27
abbrev excludes (p : Person) : Bool := decide (p = «rabbi-meir»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 65).take 1 = ["מֵאִיר."]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 106).take 1 = ["הִילָא."]) else
  false


def participant (p : Person) : Bool :=
  if p = «ina-reporting-aha» then decide ((paragraph26.drop 12).take 2 = ["רִבִּי", "אִינָא"]) else
  if p = «rav-aha» then decide ((paragraph26.drop 15).take 2 = ["רִבִּי", "אָחָא."]) else
  if p = «haggai» then decide ((paragraph26.drop 28).take 4 = ["עֲלוּ", "הָהָר", "וַהֲבֵאתֶם", "עֵץ"]) else
  false

theorem textualCase (fire ark urim tummim oil : Nat) :
    (participant «ina-reporting-aha» = true ∧
     participant «rav-aha» = true ∧
     participant «haggai» = true) ∧
    ((inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 47).take 6 = ["אֵשׁ", "וָאָרוֹן", "וְאוּרִים", "וְתוּמִּים", "וְשֶׁמֶן", "הַקּוֹדֶשׁ."]) ∧
    (fire = 1 → ark = 1 → urim = 1 → tummim = 1 → oil = 1 → fire + ark + urim + tummim + oil = 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (participant «ina-reporting-aha» = true ∧
     participant «rav-aha» = true ∧
     participant «haggai» = true) ∧
    ((inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 75).take 3 = ["לְהוֹצִיא", "לִמְרוּבֶּה", "בְגָדִים."]) ∧
    (excludes «rabbi-meir» = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveThingsLacking
