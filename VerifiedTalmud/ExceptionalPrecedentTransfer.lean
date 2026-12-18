import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 7:1:3. Resh Lakish explains Rabbi Meir’s inference from two consequences for a false accuser. The Sages challenge generalization from an exception.
MODEL: Separate the precedent from the transfer premise and leave other sanctions outside the model.
-/
namespace Talmud.ExceptionalPrecedentTransfer
open Catalog

def test (v w : Person) (p t c : Prop) := v=«rabbi-meir» ∧ w=«rabbi-shimon-b-lakish» ∧ (p ∧ t → c)

def attribution3 : List String := ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "אֲפִילוּ", "לֹא", "הִתְרוּ", "בוֹ", "אֵינוֹ", "מְשַׁלֵּם", "מֵאַחַר", "שֶׁאִילּוּ", "הִתְרוּ", "בוֹ", "הָיָה", "לוֹקֶה.", "מַתְנִיתָא", "פְלִיגָא", "עַל", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אֵלּוּ", "נְעָרוֹת", "שֶׁיֵּשׁ", "לָהֶן", "קְנָס", "וְאּלּוּ", "הִתְרוּ", "בוֹ", "אֵינוֹ", "לוֹקֶה.", "סָבַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "כְרִבִּי", "מֵאִיר", "דּוּ", "רִבִּי", "מֵאִיר", "אָמַר", "לוֹקֶה", "וּמְשַׁלֵּם.", "רִבִּי", "אַבָּהוּ", "בְשֶׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "מִן", "הַמּוֹצִיא", "שֵׁם", "רָע", "לָמַד", "רִבִּי", "מֵאִיר.", "וְעָנְשׁוּ", "אוֹתוֹ", "מָמוֹן", "וְיִסְּרוּ", "אוֹתוֹ", "מַלְקוּת.", "וְרַבָּנִין", "אָמְרִין", "לְחִידּוּשׁוֹ", "יָצָא", "הַמּוֹצִיא", "שֵׁם", "רָע", "וְדָבָר", "שֶׁהוּא", "יוֹצֵא", "בְחִידּוּשׁוֹ", "אֵין", "לְמֵידִין", "מִמֶּנּוּ.", "לְפִי", "שֶׁבְּכָל", "מָקוֹם", "אֵין", "אָדָם", "מִתְחַיֵיב", "בְּדִיבּוּרוֹ.", "וְכָאן", "אָדָם", "מִתְחַיֵיב", "בְּדִיבּוּרוֹ.", "וּכְשֵׁם", "שֶׁאֵין", "לְמֵידִין", "מִמֶּנּוּ", "לְדָבָר", "אַחֵר", "כָּךְ", "אֵין", "לְמֵידִין", "מִמֶּנּוּ", "לֹא", "לְעוֹנְשִׁין", "וְלֹא", "לְמַכּוֹת.", "וְלֹא", "כֵן", "אָמַר", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּמֵזִיד", "בְּחֵלֶב", "וּבְשׁוֹגֵג", "בְּקָרְבָּן", "מַתְרִין", "בּוֹ", "וְלוֹקֶה", "וּמֵבִיא", "קָרְבָּן.", "וְהָכָא", "יִלְקֶה", "וִישַׁלֵּם.", "רִבִּי", "בּוּן", "בַּר", "חִיָיא", "בְּשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "[אָמַר", "כְּדֵי", "רִשְׁעָתוֹ.]", "שְׁנֵי", "דְבָרִים", "מְסוּרִין", "לְבֵית", "דִּין", "אַתְּ", "תּוֹפֵס", "אֶחָד", "מֵהֶן.", "יָצָא", "דָבָר", "שֶׁהוּא", "מָסוּר", "לַשָּׁמַיִם."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution3.drop 47).take 8 = ["רִבִּי", "אַבָּהוּ", "בְשֶׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "מִן"]) else
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((attribution3.drop 128).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיא"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution3.drop 133).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק"]) else
  false

theorem criterion (p t c : Prop) (h : test «rabbi-meir» «rabbi-shimon-b-lakish» p t c) (q : p ∧ ¬c) :
    (participant «rabbi-abahu» = true ∧
     participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true) ∧
    (¬t) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (p t : Prop) :
    (participant «rabbi-abahu» = true ∧
     participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true) ∧
    (test «rabbi-meir» «rabbi-shimon-b-lakish» p t True ∧ ¬test «rabbi-meir» «rabbi-shimon-b-lakish» p t False ↔ p ∧ t) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.ExceptionalPrecedentTransfer
