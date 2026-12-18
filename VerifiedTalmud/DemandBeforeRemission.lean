import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 10:1:16. Samuel’s thirty-day protection of an unspecified loan is placed beside Rav Yehuda’s discussion of approaching release.
MODEL: Suppose remission occurs at date e and that it ends collection for this loan. Let x be origination and t demand, counting completed days. Do not resolve disputed debt classifications.
-/
namespace Talmud.DemandBeforeRemission
open Catalog

def test (v w : Person) (x e t : Nat) := v=«shmuel-(amora)» ∧ w=«rav-yehudah-b-yechezkel» ∧ (x+30≤t ∧ t<e)

def attribution16 : List String := ["תַּנֵּי", "שְׁלֹשִׁים", "יוֹם", "לֹא", "אַיְתֵיי.", "מַהוּ", "שְׁלֹשִׁים", "יוֹם", "לֹא", "אַיְתֵיי", "שְׁמוּאֵל", "אָמַר", "בְּמַלְוֶה", "אֶת", "חֲבֵירוֹ", "סְתָם", "שֶׁאֵינוֹ", "רַשַּׁאי", "לְתוֹבְעוֹ", "עַד", "שְׁלֹשִׁים", "יוֹם.", "עָאַל", "רַב", "יְהוּדָה", "וְאָמַר", "טַעֲמָא", "קָרְבָה", "שְׁנַת", "הַשֶּׁבַע", "שְׁנַת", "הַשְּׁמִיטָּה", "לֹא", "הִיא", "שְׁנַת", "שֶׁבַע", "וְלֹא", "הִיא", "שְׁנַת", "הַשְּׁמִיטָּה.", "מַה", "תַלְמוּד", "לוֹמַר", "קָרְבָה", "שְׁנַת", "הַשֶּׁבַע", "שְׁנַת", "הַשְּׁמִיטָּה.", "שֶׁלֹּא", "תֹאמַר", "כָּל", "שְׁלֹשִׁים", "יוֹם", "אֵינוֹ", "רַשַּׁאי", "לְתוֹבְעוֹ.", "לְאַחַר", "שְׁלֹשִׁים", "יוֹם", "בְּהַשְׁמֵט", "כְּסָפִים", "וְהוּא", "לֹא", "יִגְבֵּינוֹ", "לְפוּם", "כֵּן", "צָרַךְ", "מֵימַר", "קָרְבָה", "שְׁנַת", "הַשֶּׁבַע", "שְׁנַת", "הַשְּׁמִיטָּה.", "לֹא", "כֵן", "אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל", "רַב", "עַמְרָם", "רַב", "מַתָּנָה", "בְשֵׁם", "רַב", "הַמַּלְוֶה", "אֶת", "חֲבֵירוֹ", "עַל", "מְנָת", "שֶׁלֹּא", "לְתוֹבְעוֹ", "הַשְּׁבִיעִית", "מְשַׁמְּטָתוֹ.", "אַשְׁכַּח", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל", "קָרְבָה", "שְׁנַת", "הַשֶּׁבַע", "שְׁנַת", "הַשְּׁמִיטָּה.", "לֹא", "הִיא", "שְׁנַת", "הַשֶּׁבַע", "שְׁנַת", "הַשְּׁמִיטָּה.", "וּמַה", "תַלְמוּד", "לוֹמַר", "קָרְבָה", "שְׁנַת", "הַשֶּׁבַע", "שְׁנַת", "הַשְּׁמִיטָּה", "שֶׁלֹּא", "תֹאמַר", "כָּל", "שֵׁשׁ", "שָׁנִים", "שָׂדֵהוּ", "לְפָנַיי", "כַּרְמוֹ", "לְפָנַיי", "וּלְאַחַר", "שֵׁשׁ", "שָׁנַים", "בְּהַשְׁמֵט", "כְּסָפִים", "וְהוּא", "לֹא", "יִגְבֵּינוֹ", "לְפוּם", "כֵּן", "צָרַךְ", "מֵימַר", "קָרְבָה", "שְׁנַת", "הַשֶּׁבַע", "שְׁנַת", "הַשְּׁמִיטָּה."]

def participant (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((attribution16.drop 76).take 4 = ["רִבִּי", "בָּא", "בַּר", "מָמָל"]) else
  if p = «rav-amram» then decide ((attribution16.drop 80).take 2 = ["רַב", "עַמְרָם"]) else
  if p = «rav-matenah» then decide ((attribution16.drop 82).take 2 = ["רַב", "מַתָּנָה"]) else
  if p = «rav» then decide ((attribution16.drop 84).take 2 = ["בְשֵׁם", "רַב"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution16.drop 97).take 2 = ["רִבִּי", "יִשְׁמָעֵאל"]) else
  false

theorem criterion (x e t : Nat) (q : test «shmuel-(amora)» «rav-yehudah-b-yechezkel» x e t) :
    (participant «rebbi-abba-b-rebbi-mamal» = true ∧
     participant «rav-amram» = true ∧
     participant «rav-matenah» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (31≤e-x ∧ test «shmuel-(amora)» «rav-yehudah-b-yechezkel» x e (x+30) ∧ test «shmuel-(amora)» «rav-yehudah-b-yechezkel» x e (e-1)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«rav-yehudah-b-yechezkel»] at * <;> grind

theorem boundary (x e t k : Nat) (q : test «shmuel-(amora)» «rav-yehudah-b-yechezkel» x e t) :
    (participant «rebbi-abba-b-rebbi-mamal» = true ∧
     participant «rav-amram» = true ∧
     participant «rav-matenah» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (test «shmuel-(amora)» «rav-yehudah-b-yechezkel» (x+k) e t ↔ k≤t-x-30) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«rav-yehudah-b-yechezkel»] at * <;> grind

end Talmud.DemandBeforeRemission
