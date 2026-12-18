import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 16:1:6. Rabbi Yishmael calls destroying written blessings more serious than writing them.
MODEL: Model the difference between writing a text ineligible for rescue and directly destroying it. An accidental loss in this model needs exposure to fire and absence of rescue. Deliberate destruction does not. This tests a difference in risk without assigning penalties.
-/
namespace Talmud.BenedictionRiskDistinction
open Catalog

def test (v : Person) (f r d : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (d ∨ f ∧ ¬r)

def attribution6 : List String := ["בְּרָכוֹת", "שֶׁכָּתוּב", "בָּהֶן", "עִנְיָינוֹת", "הַרְבֶּה", "מִן", "הַתּוֹרָה", "אֵין", "מַצִּילִין", "אוֹתָן", "מִפְּנֵי", "הַדְּלֵיקָה.", "מִיכָּן", "אָמְרוּ.", "כּוֹתְבֵי", "בְרָכוֹת", "שׂוֹרְפֵי", "תוֹרָה.", "מַעֲשֶׂה", "בְאֶחָד", "שֶׁהָיָה", "כוֹתֵב", "בְּרָכוֹת", "וְהָלַךְ", "רִבִּי", "יִשְׁמָעֵאל", "לְבוֹדְקוֹ.", "כֵּיוָן", "שֶׁהִרְגִּישׁ", "בְּקוֹל", "פַּעֲמוֹתָיו", "שֶׁלְרִבִּי", "יִשְׁמָעֵאל", "נָטַל", "תַּכְרִיךְ", "שֶׁלִּבְרָכוֹת", "וּזְרָקָן", "לְתוֹךְ", "סֵפֶל", "שֶׁל", "מַיִם.", "כִּלְשׁוֹן", "הַזֶּה", "אָמַר", "לוֹ.", "גָּדוֹל", "עוֹנֶשׁ", "הָאַחֲרוֹן", "מִן", "הָרִאשׁוֹן.", "אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "הָדָא", "אֲגַדְתַּא", "הָכּוֹתְבָהּ", "אֵין", "לוֹ", "חֶלֶק.", "הַדּוֹרְשָׁהּ", "מִתְחָרֵךְ.", "הַשּׁוֹמְעָהּ", "אֵינוֹ", "מְקַבֵּל", "שָׂכָר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution6.drop 51).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  false

theorem criterion (f r : Prop) :
    (participant «rabbi-yehoshua-b-levi» = true) ∧
    (test «rabbi-yishmael-b-elisha» f r True ∧ ¬test «rabbi-yishmael-b-elisha» f r False ↔ ¬f ∨ r) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (f d : Prop) :
    (participant «rabbi-yehoshua-b-levi» = true) ∧
    (test «rabbi-yishmael-b-elisha» f False d ∧ ¬test «rabbi-yishmael-b-elisha» f True d ↔ f ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.BenedictionRiskDistinction
