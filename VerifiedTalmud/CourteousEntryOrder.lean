import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 9:1:2. Rabbi Haggai relates how the scholars each invited someone else to enter first and ended up entering intermittently.
MODEL: Model strict precedence requests between three visitors in a hypothetical cycle. The text gives no group size or exact requests. Avoid choosing between readings of the servant’s instruction.
-/
namespace Talmud.CourteousEntryOrder
open Catalog

def test (v : Person) (a b c : Nat) := v=«rabbi-haggai» ∧ (a<b ∧ b<c)

def attribution2 : List String := ["הלכה:", "הַפִּיגָם", "וְהָרִיבוֹזִין", "וכו׳.", "אָמַר", "רִבִּי", "חַגַּיי", "סֵירוּגִין", "וַחֲלוֹגְלוּגוֹת", "וּמִי", "גָדוֹל", "בְּחָכְמָה", "וּבְשָׁנִים", "אַצְרַכְתְּ", "לַחֲבֵרַיָיא", "אָמְרִין", "נִיסּוּק", "וְנִשְׁאַל", "לְאִילֵּין", "דִּבְבֵית", "רִבִּי", "סָלְקוּן", "מִישְׁאוֹל", "וְיָצָאת", "שִׁפְחָה", "מִשֶּׁל", "בֵית", "רִבִּי", "וְאָמְרָה", "לָהֶן", "הִיכָּנְסוּ", "לִשְׁנַיִם", "אָמְרִין", "יֵיעוֹל", "פַּלָּן", "קֳדָמַאי", "יֵיעוֹל", "פַּלָּן", "קֳדָמַאי", "שׁוֹרוּן", "עָלְלִין", "קְטָעִין", "קְטָעִין.", "אָמְרָה", "לָהֶן", "מִפְּנֵי", "מַה", "אַתֶּם", "נִכְנָסִין", "סֵירוּגִין", "סֵירוּגִין.", "חַד", "רִבִּי", "הֲוָה", "טְעִין", "פַּרְפָּחִינַיָּה", "בְגוֹלְתֵיהּ", "וְנָפלוּן", "מִינֵּיהּ.", "אָמְרָה", "לֵיהּ", "רִבִּי", "רִבִּי", "נִתְפָּזְרוּ", "חֲלוֹגְלֹגוֹתֶיךָ."]

def participant (p : Person) : Bool :=
  if p = «maid-rebbi-sheviit» then decide ((attribution2.drop 24).take 4 = ["שִׁפְחָה", "מִשֶּׁל", "בֵית", "רִבִּי"]) else
  if p = «rabi» then decide ((attribution2.drop 19).take 2 = ["דִּבְבֵית", "רִבִּי"]) else
  false

theorem criterion (a b c : Nat) (h : test «rabbi-haggai» a b c) :
    (participant «maid-rebbi-sheviit» = true ∧
     participant «rabi» = true) ∧
    (¬test «rabbi-haggai» b c a ∧ a+2≤c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a c : Nat) :
    (participant «maid-rebbi-sheviit» = true ∧
     participant «rabi» = true) ∧
    ((∃ b : Nat, test «rabbi-haggai» a b c) ↔ a+2≤c) := by
  refine ⟨by decide, ?_⟩
  simp [test] <;> constructor
  · rintro ⟨b,h⟩
    omega
  · intro h
    exact ⟨a+1, by omega⟩

end Talmud.CourteousEntryOrder
