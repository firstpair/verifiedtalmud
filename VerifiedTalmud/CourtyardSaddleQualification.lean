import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 5:4:2. Rabbi Zeira extends the courtyard discussion to the saddle. The text distinguishes warming from two load fittings.
MODEL: Compare the warming rationale alone with both stated qualifications for the cited arrangement.
-/
namespace Talmud.CourtyardSaddleQualification
open Catalog

def test (v : Person) (warm belt lowered strict : Prop) := v=«rav-zera» ∧ warm ∧ (strict → ¬belt ∧ ¬lowered)

def attribution2 : List String := ["הלכה:", "אֵין", "חֲמוֹר", "יוֹצֵא", "בַּמַּרְדַּעַת", "כול׳.", "תַּנֵּי.", "אֲבָל", "מְטַיֵיל", "הוּא", "בָהּ", "בֶּחָצֵר.", "רִבִּי", "שְׁמוּאֵל", "בְשֵׁם", "רִבִּי", "זְעִירָא.", "אַף", "לְעִנְיָין", "אִיכּוּף", "כֵּן.", "תַּנֵּי.", "יוֹצֵא", "הוּא", "הַחֲמוֹר", "בְּאִיכּוּף", "שֶׁלּוֹ", "בִּשְׁבִיל", "לְחַמְמוֹ.", "אֲבָל", "לֹא", "יִקְשׁוֹר", "אֶת", "הַמַּסְרוֹכֵי", "וְלֹא", "יַשְׁפִּיל", "אֶת", "הָרְצוּעָה", "שֶׁתַּחַת", "זְנָבוֹ.", "רִבִּי", "יִרְמְיָה", "בְעָא", "קוֹמֵי", "רִבִּי", "זְעִירָא.", "מְנָן", "אִילֵּין", "מִילַּיָיא.", "דְּתַנִּינָן.", "הִילְכוֹת", "שַׁבָּת", "כַּהֲרָרִים", "תְּלוּיִין", "בִּסְעָרָה.", "וְאַתְּ", "אָמַר", "הָכֵן.", "וִיתִיבִינֵיהּ.", "מַה", "בֵּין", "סוּלָּם", "לְקִישּׁוּשׁוֹת.", "סוּלָּם", "יֵשׁ", "בּוֹ", "מַמָּשׁ.", "קִישּׁוּשִׁיּוֹת", "אֵין", "בָּהֶן", "מַמָּשׁ.", "אָמַר", "רִבִּי", "חֲנִינָה.", "וִיתִיבִינֵהּ.", "מַה", "בֵּין", "קִישּׁוּשׁוֹת", "לְקַמֵיעַ", "מוּמְחֶה.", "דְּתַנֵּי", "אָסוּר", "לִבְהֵמָה", "לָצֵאת", "בְּקַמֵיעַ", "מוּמְחֶה.", "אָמַר", "רִבִּי", "אֶבְדַּיְמֵי.", "וִיתִיבִינֵיהּ.", "מַה", "בֵּין", "קִישּׁוּשׁוֹת", "לְאֶגֶד", "שֶׁעַל", "גַּבֵּי", "הַמַּכָּה.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "אֵין", "יוֹצְאִין", "בְּקִישּׁוּשׁוֹת.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "יוֹצְאִין.", "אָמַר", "רִבִּי", "חִיָיא", "בַּר", "אָדָא.", "תַּנָּיִין", "אִינּוּן.", "מַה", "דָמַר.", "יוֹצְאִין", "בְּקִישּׁוּשׁוֹת.", "יוֹצְאִין", "בְּאֶגֶד", "שֶׁעַל", "גַּבֵּי", "הַמַּכָּה.", "וּמָאן", "דָּמַר.", "אֵין", "יוֹצְאִין", "בְּקִישּׁוּשׁוֹת.", "אֵין", "יוֹצְאִין", "בְּאֶגֶד", "שֶׁעַל", "גַּבֵּי", "הַמַּכָּה."]

def participant (p : Person) : Bool :=
  if p = «rebbi-samuel» then decide ((attribution2.drop 12).take 2 = ["רִבִּי", "שְׁמוּאֵל"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution2.drop 40).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution2.drop 72).take 2 = ["רִבִּי", "חֲנִינָה."]) else
  if p = «rebbi-eudaimon» then decide ((attribution2.drop 87).take 2 = ["רִבִּי", "אֶבְדַּיְמֵי."]) else
  if p = «rebbi-hiyya-b-ada» then decide ((attribution2.drop 108).take 4 = ["רִבִּי", "חִיָיא", "בַּר", "אָדָא."]) else
  false

theorem criterion (w b l : Prop) :
    (participant «rebbi-samuel» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rebbi-eudaimon» = true ∧
     participant «rebbi-hiyya-b-ada» = true) ∧
    (test «rav-zera» w b l False ∧ ¬test «rav-zera» w b l True ↔ w ∧ (b ∨ l)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (w b l : Prop) :
    (participant «rebbi-samuel» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rebbi-eudaimon» = true ∧
     participant «rebbi-hiyya-b-ada» = true) ∧
    (test «rav-zera» w b l True ↔ test «rav-zera» w b False True ∧ test «rav-zera» w False l True) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.CourtyardSaddleQualification
