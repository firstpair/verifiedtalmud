import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 2:1:9. Two measures for two qab are juxtaposed before differing reports in Rav Huna’s name.
MODEL: Compare only the anonymous motivating measures. Use ninety-sixths of a qab and a weak threshold convention for a quarter versus one twenty-fourth of two. No assignment of nine or eight to individual transmitters.
-/
namespace Talmud.SeedMeasureConflict
open Catalog

def test (b : Prop) (x : Nat) := b ∧ 4*x≥96 ∨ ¬b ∧ 24*x≥192

def attribution9 : List String := ["וְתַנֵּי", "עַלָּהּ", "כְּגוֹן", "שְׁלֹשֶׁת", "קַבִּין", "וְאַרְבָּעַת", "קַבִּין", "הָא", "קַבַּיִים", "אֶחָד", "מֵעֶשְׂרִים", "וְאַרְבַּע.", "בֶּאֱמֶת", "אָמַר", "רִבִּי", "לָעְזָר", "כָּל", "מָקוֹם", "שֶׁשָּׁנוּ", "בֶּאֱמֶת", "הֲלָכָה", "לְמֹשֶׁה", "מִסִּינַי.", "וְתַנֵּי", "עֲלָהּ", "כְּגוֹן", "קַב", "וַחֲצִי", "קַב.", "הָא", "קַבַּיִים", "בְּרוֹבַע.", "הָכָא", "אַתְּ", "אָמַר", "קַבַּיִים", "בְּרוֹבַע.", "וְהָכָא", "אַתְּ", "אָמַר", "קַבַּיִים", "אֶחָד", "מֵעֶשְׂרִים", "וְאַרְבָּעָה.", "רִבִּי", "זְעִירָא", "וְרִבִּי", "אָבוּנָא", "בְשֵׁם", "רַב", "הוּנָא.", "חַד", "אָמַר", "תִּשְׁעַת", "קַבִּין", "וְחָרָנָה", "אָמַר", "עַד", "שְׁמוֹנֶה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution9.drop 14).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «moses» then decide ((attribution9.drop 21).take 1 = ["לְמֹשֶׁה"]) else
  if p = «rav-zera» then decide ((attribution9.drop 44).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rebbi-abuna» then decide ((attribution9.drop 46).take 2 = ["וְרִבִּי", "אָבוּנָא"]) else
  if p = «rav-huna» then decide ((attribution9.drop 49).take 2 = ["רַב", "הוּנָא."]) else
  false

theorem criterion (x : Nat) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «moses» = true ∧
     participant «rav-zera» = true ∧
     participant «rebbi-abuna» = true ∧
     participant «rav-huna» = true) ∧
    (test False x ∧ ¬test True x ↔ 8≤x ∧ x<24) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem boundary (x : Nat) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «moses» = true ∧
     participant «rav-zera» = true ∧
     participant «rebbi-abuna» = true ∧
     participant «rav-huna» = true) ∧
    (test False x ↔ test True (3*x)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.SeedMeasureConflict
