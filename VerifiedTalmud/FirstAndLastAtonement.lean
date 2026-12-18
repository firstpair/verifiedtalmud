import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:2:17. Rabbi Yohanan and Resh Lakish choose opposite offerings in the sequence of five.
MODEL: Count non-selected offerings before and after the selected one. Track the four as voluntary funds or rejected according to the report, not as additional atonements.
-/
namespace Talmud.FirstAndLastAtonement
open Catalog

def test (v : Person) (a b d r : Nat) := (v=«rabbi-yochanan-b-napacha» ∧ a=0 ∧ b=4 ∧ d=b ∧ r=0) ∨ (v=«rabbi-shimon-b-lakish» ∧ a=4 ∧ b=0 ∧ d=0 ∧ r=a)

def attribution17 : List String := ["מוֹדֶה", "רִבִּי", "יוֹחָנָן", "שֶׁאִם", "הָיְתָה", "רִאשׁוֹנָה", "קַיֶימֶת", "שֶׁהִיא", "נִדְחֵית.", "מַה", "יֵעָשֶׂה", "בָהּ.", "רִבִּי", "יָסָא", "אָמַר.", "תְּלוּיָה", "בְכַפָּרָה.", "לְפוּם", "כֵּן", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "הֲוִי", "עָלֶיהָ.", "אָכַל", "חֲמִשָּׁה", "זֵיתִים", "וְנִתְוַדַּע", "לוֹ", "בָּרִאשׁוֹן", "וּמֵבִיא", "קָרְבָּן.", "בַּשֵּׁינִי", "וּמֵבִיא", "קָרְבָּן.", "בַּשְּׁלִישִׁי", "וּמַקְרִיב", "קָרְבָּן.", "בָּרְבִיעִי", "וּמַקְרִיב", "קָרְבָּן.", "בַּחֲמִישִּׁי", "וּמַקְרִיב", "קָרְבָּן.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "נִתְכַּפֵּר", "לוֹ", "בָּרִאשׁוֹן", "שֶׁהוּא", "לִפְנֵי", "אֲכִילַת", "כּוּלְּהֶם", "וְהַשְּׁאָר", "יִפְּלוּ", "לִנְדָבָה.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "נִתְכַּפֵּר", "לוֹ", "בָּאַחֲרוֹנָה", "שֶׁהוּא", "לִאַחַר", "אֲכִילַת", "כּוּלְּהֶם", "וְהַשְּׁאָר", "יִדְּחוּ.", "רַב", "חִסְדָּא", "וְרַב", "הַמְנוּנָא.", "רַב", "חִסְדָּא", "כְּרִבִּי", "יוֹחָנָן.", "וְרַב", "הַמְנוּנָא", "כְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "מְתִיב", "רַב", "חִסְדָּא", "לְרַב", "הַמְנוּנָא.", "וְהָא", "מַתְנִיתָא", "מְסַיְיעָה", "לָךְ", "וּפְלִיגָא", "עָלַי.", "אִם", "הָיְתָה", "יְדִיעָה", "בֵּנְתַיִים.", "כְּשֵׁם", "שֶׁהוּא", "מֵבִיא", "חַטָּאת", "עַל", "כָּל", "אַחַת", "וְאַחַת", "כָּךְ", "הוּא", "מֵבִיא", "אָשָׁם", "תָּלוּי", "עַל", "כָּל", "אַחַת", "וְאַחַת.", "אִילּוּ", "תַנָּא", "אָשָׁם", "וְקָם", "לֵיהּ.", "יְאוּת.", "אָמַר", "רִבִּי", "חִינְנָה.", "אֲפִילוּ", "כֵן", "לִצְדָדִין", "דְּתֵימַר", "כֵּן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((attribution17.drop 12).take 2 = ["רִבִּי", "יָסָא"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution17.drop 19).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rav-chisda» then decide ((attribution17.drop 76).take 3 = ["רַב", "חִסְדָּא", "כְּרִבִּי"]) else
  if p = «hamnuna-horayot-offerings» then decide ((attribution17.drop 80).take 3 = ["וְרַב", "הַמְנוּנָא", "כְּרִבִּי"]) else
  if p = «hinena-horayot-offerings» then decide ((attribution17.drop 125).take 2 = ["רִבִּי", "חִינְנָה."]) else
  false

theorem criterion (a b d r : Nat) (h : test «rabbi-yochanan-b-napacha» a b d r ∨ test «rabbi-shimon-b-lakish» a b d r) :
    (participant «rabbi-assi» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rav-chisda» = true ∧
     participant «hamnuna-horayot-offerings» = true ∧
     participant «hinena-horayot-offerings» = true) ∧
    (a+b=d+r ∧ d+r+1=5 ∧ (a=0 ↔ r=0)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (a b d r : Nat) (h : test «rabbi-yochanan-b-napacha» a b d r) :
    (participant «rabbi-assi» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rav-chisda» = true ∧
     participant «hamnuna-horayot-offerings» = true ∧
     participant «hinena-horayot-offerings» = true) ∧
    (test «rabbi-shimon-b-lakish» b a r d ∧ ¬test «rabbi-shimon-b-lakish» b a d r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.FirstAndLastAtonement
