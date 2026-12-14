import VerifiedTalmud.Catalog
/-! 1:1:22. The first flag marks one to whom Scripture ascribes thought, the second a gentile. The objection is that a gentile, who has no such thought, still gives heave. Only one who bears responsibility for sin gives heave; the same objection from the gentile follows, and Rebbi Hoshaia’s baraita that gentiles have no thought is limited to preparation for impurity. Here the first flag marks responsibility for sin. -/
namespace Talmud.ThoughtAndResponsibilityForHeave
open Catalog

def words : List String := ["תַּנֵּי", "בְשֵׁם", "רִבִּי", "מֵאִיר", "לְעוֹלָם", "אֵין", "תְּרוּמָתוֹ", "תְרוּמָה", "עַד", "שֶׁיָּבִיא", "שְׁתֵּי", "שְׂעָרוֹת.", "רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא", "בְּשֵׁם", "רַבָּנִין", "וְנֶחְשַׁב", "לָכֶם", "תְּרוּמַתְכֵם", "אֶת", "שֶׁכָּתוּב", "בּוֹ", "מַחֲשָׁבָה", "תוֹרֵם.", "וְאֶת", "שֶׁאֵין", "כָּתוּב", "בּוֹ", "מַחֲשָׁבָה", "אֵינוֹ", "תוֹרֵם.", "הָתִיבוּן", "הֲרֵי", "גוֹי", "שֶׁאֵין", "כָּתוּב", "בּוֹ", "מַחֲשָׁבָה", "וְתוֹרֵם.", "רִבִּי", "יוּדָה", "בְשֵׁם", "רִבִּי", "הִילָא", "וְלֹא", "תִשְׂאוּ", "עָלָיו", "חֵטְא", "אֶת", "שֶׁהוּא", "בִנְשִׂיאַות", "עָוֹן", "תּוֹרֵם", "וְאֶת", "שֶׁאֵינוֹ", "בִנְשִׂיאַות", "עָוֹן", "אֵינוֹ", "תוֹרֵם.", "הָתִיבוּן", "הֲרֵי", "גוֹי", "אֵינוֹ", "בִנְשִׂיאַות", "עָוֹן", "וְתוֹרֵם.", "וְתַנֵּי", "רִבִּי", "הוֹשַׁעְיָה", "גוֹיִם", "אֵין", "לָהֶן", "מַחֲשָׁבָה.", "תַּמָּן", "לְהַכְשִׁיר", "וְכָאן", "לִתְרוּמָה."]

abbrev givesHeave (meetsCriterion isGentile : Bool) := meetsCriterion || isGentile

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["מֵאִיר"]) else
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 13).take 3 = ["אַבָּא", "בַּר", "כַּהֲנָא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 45).take 1 = ["הִילָא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 70).take 1 = ["הוֹשַׁעְיָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 26).take 6 = ["וְאֶת", "שֶׁאֵין", "כָּתוּב", "בּוֹ", "מַחֲשָׁבָה", "אֵינוֹ"]) ∧
    (givesHeave true false = true ∧ givesHeave false true = true ∧ givesHeave false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 50).take 4 = ["אֶת", "שֶׁהוּא", "בִנְשִׂיאַות", "עָוֹן"]) ∧
    (givesHeave false true = true ∧ givesHeave true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThoughtAndResponsibilityForHeave
