import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 4:5:22. Rabbi Hanina son of Rabbi Abbahu describes one absent fish kind on return from exile.
MODEL: Exclude the unnumbered birds. Count shibuta as one of the seven hundred fish kinds, with all eight hundred locust kinds returning. Test hypothetical additional missing kinds separately.
-/
namespace Talmud.ShibutaReturnCount
open Catalog

def test (v : Person) (f l x : Nat) := v=«rebbi-hananiah-b-rebbi-abbahu» ∧ (f+1+x=700 ∧ l=800)

def attribution22 : List String := ["תַּנֵּי.", "רִבִּי", "יוֹסֵי", "אוֹמֵר.", "חֲמִשִּׁים", "וּשְׁתַּיִם", "שָׁנָה", "לֹא", "נִרְאֶה", "עוֹף", "טַס", "בְּאֶרֶץ", "יִשְׂרָאֵל.", "מַה", "טַעַם.", "מֵעוֹף", "וְעַד", "בְּהֵמָה", "נָדְדוּ", "הָלָכוּ.", "אָמַר", "רִבִּי", "חֲנִינָה.", "קוֹדֶם", "לְאַרְבָּעִים", "שָׁנָה", "עַד", "שֶׁלֹּא", "גָלֹו", "יִשְׂרָאֵל", "לְבָבֶל", "נָטְעוּ", "תְמָרִים", "בְּבָבֶל.", "עַל", "יְדֵי", "שֶׁיְּהוּ", "לְהוּטִים", "אַחַר", "מְתִיקָה.", "שֶׁהִיא", "מְרַגֶּלֶת", "אֶת", "הַלָּשׁוֹן", "לַתּוֹרָה.", "אָמַר", "רִבִּי", "חֲנִינָה", "בְרֵיהּ", "דֵּרִבִּי", "אַבָּהוּ.", "שְׁבַע", "מְאוֹת", "מִינֵי", "דָגִים", "טְהוֹרִים", "וּשְׁמוֹנֶה", "מְאוֹת", "מִינֵי", "חֲגָבִים", "טְהוֹרִים", "וּלְעוֹף", "אֵין", "מִסְפָּר", "כּוּלְּהֹם", "גָּלוּ", "עִם", "יִשְׂרָאֵל", "לְבָבֶל.", "וּכְשֶׁחָזְרוּ", "כּוּלְּהֹם", "חָזְרוּ", "עִמָּהֶן", "חוּץ", "מִן", "הַדָּג", "הַנִּקְרָא", "שִׁיבּוּטָא.", "וְדָגִים", "הֵיאַךְ", "גָּלוּ.", "רִבִּי", "חוּנָה", "בַּר", "יוֹסֵף", "אָמַר.", "דֶּרֶךְ", "הַתְּהוֹם", "גָלוּ", "וְדֶרֶךְ", "הַתְּהוֹם", "חָזְרוּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution22.drop 1).take 3 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר."]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution22.drop 20).take 4 = ["אָמַר", "רִבִּי", "חֲנִינָה.", "קוֹדֶם"]) else
  if p = «huna-bar-joseph-fish» then decide ((attribution22.drop 81).take 4 = ["רִבִּי", "חוּנָה", "בַּר", "יוֹסֵף"]) else
  if p = «jeremiah» then decide ((attribution22.drop 15).take 5 = ["מֵעוֹף", "וְעַד", "בְּהֵמָה", "נָדְדוּ", "הָלָכוּ."]) else
  false

theorem criterion (f l x : Nat) (h : test «rebbi-hananiah-b-rebbi-abbahu» f l x) :
    (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «huna-bar-joseph-fish» = true ∧
     participant «jeremiah» = true) ∧
    (l-f=101+x ∧ 1500-(l+f)=x+1) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (f l x : Nat) (h : test «rebbi-hananiah-b-rebbi-abbahu» f l x) :
    (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «huna-bar-joseph-fish» = true ∧
     participant «jeremiah» = true) ∧
    (f+l=1499 ↔ x=0) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ShibutaReturnCount
