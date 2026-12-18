import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 7:2:3. The revised explanation of Rabbi Meir distinguishes a change due to misconduct from a status already lost through marriage.
MODEL: Compare that distinction with the original suggested inability to return. Let r indicate eligibility to return, m prior loss through marriage, and d a change due to the act. Test the proposed conditions only.
-/
namespace Talmud.MeirDisqualificationSource
open Catalog

def test (v : Person) (u r m d : Prop) := v=«rabbi-meir» ∧ ((u ∧ d ∧ ¬m) ∨ (¬u ∧ ¬r))

def attribution3 : List String := ["מַה", "טַעֲמָא", "דְרִבִּי", "מֵאִיר", "כִּי", "תֵחֵל", "לִזְנוֹת", "בֵּית", "אָבִיהָ.", "אֶת", "שֶׁאֵינָהּ", "רְאוּיָה", "לַחֲזוֹר", "לְבֵית", "אָבִיהָ.", "יָצָאת", "זוֹ", "שֶׁהִיא", "רְאוּיָה", "לַחֲזוֹר", "לְבֵית", "אָבִיהָ.", "נִישְׂאֵת", "לְכָשֵׁר", "וְזִינָת", "הֲרֵי", "הִיא", "רְאוּיָה", "לַחֲזוֹר", "לְבֵית", "אָבִיהָ.", "מַיי", "כְדוֹן", "כִּי", "תֵחֵל", "לִזְנוֹת", "אֶת", "שֶׁחִילּוּלָהּ", "מַחְמַת", "הַזְּנוּת", "וְלֹא", "חִילּוּלָהּ", "מַחְמַת", "נִישּׂוּאִין.", "מַה", "טַעֲמָא", "דְרַבָּנִין", "וּבַת", "אִישׁ", "כֹּהֵן", "מִכָּל", "מָקוֹם.", "מֵעַתָּה", "וַאֲפִילּוּ", "חֲלָלָה", "מִבְּנָהּ.", "תַּנָּא", "רִבִּי", "חִינְנָא", "בַר", "פַּפָּא", "קוֹמֵי", "רִבִּי", "זְעִירָא", "דְּרִבִּי", "יִשְׁמָעֵאל", "אֶת", "אָבִיהָ", "הִיא", "מְחַלֶּלֶת.", "אֶת", "שֶׁחִילּוּלָהּ", "מַחְמַת", "עַצְמָהּ.", "וְלֹא", "שֶׁחִילּוּלָהּ", "מַחְמַת", "אָבִיהָ.", "אָמַר", "רִבִּי", "חֲנִינָה", "שׁוֹנֶה", "אֲנִי", "עַל", "דְּרִבִּי", "יִשְׁמָעֵאל", "וַאֲפִילוּ", "חֲלָלָה", "מִבְּנָהּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((attribution3.drop 57).take 4 = ["רִבִּי", "חִינְנָא", "בַר", "פַּפָּא"]) else
  if p = «rav-zera» then decide ((attribution3.drop 62).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution3.drop 64).take 3 = ["דְּרִבִּי", "יִשְׁמָעֵאל", "אֶת"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution3.drop 79).take 2 = ["רִבִּי", "חֲנִינָה"]) else
  false

theorem criterion (r m d : Prop) :
    (participant «rabbi-hanina-b-pappa» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (test «rabbi-meir» False r m d ∧ ¬test «rabbi-meir» True r m d ↔ ¬r ∧ (m ∨ ¬d)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (r m : Prop) :
    (participant «rabbi-hanina-b-pappa» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (test «rabbi-meir» True r m True ∧ ¬test «rabbi-meir» False r m True ↔ r ∧ ¬m) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.MeirDisqualificationSource
