import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 6:5:2. Rabbi Abba suggests the defendant was already released on a demand during minority.
MODEL: Compare an earlier demand with first presentation after majority, measuring order only. The general minor-deposit argument remains distinct.
-/
namespace Talmud.PriorMinorDemand
open Catalog

def test (v : Person) (d m t : Nat) := v=«rabbi-abba» ∧ (d<m ∧ m≤t)

def attribution2 : List String := ["הלכה:", "אֵין", "נִשְׁבָּעִין", "עַל", "טַעֲנַת", "חֵרֵשׁ", "שׁוֹטֶה", "וְקָטָן", "כול׳.", "כְּתִיב", "כִּי", "יִתֵּן", "אִישׁ", "אֶל", "רֵעֵהוּ.", "פְּרָט", "לְקָטָן.", "עַד", "כְּדוֹן", "בְּשֶׁנָּתַן", "לוֹ", "קָטָן", "וּתְבָעוֹ", "קָטָן.", "נָתַן", "לוֹ", "קָטָן", "וּתְבָעוֹ", "גָּדוֹל.", "תַּלְמוּד", "לוֹמַר", "רֵעֵהוּ.", "עַד", "שֶׁיְּהֵא", "נְתִינָתוֹ", "וּתְבִיעָתוֹ", "שָׁוִין.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל.", "לֵית", "הָדָא", "פְשִׁיטָא", "עַל", "דְּרִבִּי", "יוֹחָנָן", "דְּאָמַר.", "הַטּוֹעֵן", "לַחֲבֵירוֹ", "טַעֲנַת", "גַּנָּב", "בָּאֲבֵידָה", "חַיָיב.", "אֵיכָן", "אֲבֵידָתִי.", "אָמַר", "לוֹ.", "נִגְנְבָה.", "אָמַר", "רִבִּי", "בָּא.", "תִּיפְתָּר", "שֶׁאָמַר", "לוֹ.", "עַד", "שֶׁאַתְּ", "קָטָן", "תְּבַעְתָּנִי", "וְנִפְטַרְתִּי", "מִשְּׁבוּעָתָךְ.", "שְׁבוּעַת", "יְי", "תִּהְיֶה", "בֵּין", "שְׁנֵיהֶם.", "לְהוֹצִיא", "הַיּוֹרֵשׁ.", "רִבִּי", "אִילָא", "בְשֵׁם", "רִבִּי", "יָסָא.", "בְּיוֹרְשָׁיו", "הִיא", "מַתְנִיתָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution2.drop 46).take 3 = ["דְּרִבִּי", "יוֹחָנָן", "דְּאָמַר."]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution2.drop 79).take 3 = ["רִבִּי", "אִילָא", "בְשֵׁם"]) else
  if p = «rabbi-assi» then decide ((attribution2.drop 82).take 2 = ["רִבִּי", "יָסָא."]) else
  false

theorem criterion (d m t : Nat) (h : test «rabbi-abba» d m t) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-assi» = true) ∧
    (d<t ∧ ¬test «rabbi-abba» t m t) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (d m t k : Nat) (h : test «rabbi-abba» d m t) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-assi» = true) ∧
    (test «rabbi-abba» (d+k) m t ↔ k<m-d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.PriorMinorDemand
