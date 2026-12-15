import VerifiedTalmud.Catalog
/-! 4:1:28–29. The first flag says the day is a New Moon, the second that one follows Rebbi Yose, who reads blessings and curses. Rebbi Yudan of Kappadokia in the name of Rebbi Yehudah ben Pazi reads the New Moon portion. Rebbi Yose is identified with Rebbi Yose ben Zevida, as the project assumes; Rebbi Mana is left unnamed. The first flag says the day is a New Moon, the second that it is Ḥanukkah. Rebbi Ḥelbo cites the Mishnah before Rebbi Ammi: one interrupts for New Moons, Ḥanukkah and Purim, supporting Rebbi Jeremiah’s answer to Jeremiah the Scribe. -/
namespace Talmud.NewMoonReadingOnAFastDay
open Catalog

def paragraph28 : List String := ["בְּמַה", "קוֹרִין.", "רִבִּי", "יוֹסֵי", "אָמַר", "קוֹרִין", "בְּרָכוֹת", "וּקְלָלוֹת.", "אָמַר", "לֵיהּ", "רִבִּי", "מָנָא", "כְּגוֹן", "מוֹדַעְתּוּן", "[בּוֹ]", "תַּעֲנִית", "רְבִיעִין", "עַל", "מֵעֵיהוֹן", "וְלֹא", "יָדְעִין", "דְּהִיא", "תַעֲנִיתָא.", "אָמַר", "לֵיהּ", "לְהוֹדִיעָךְ", "שֶׁקּוֹרִין", "בְּרָכוֹת", "וּקְלָלוֹת.", "רִבִי", "יוּדָן", "קַפּוֹדָקִיָּא", "אָמַר", "קוֹמֵי", "רִבִּי", "יוֹסֵי", "בְּשֵׁם", "רִבִּי", "יוּדָה", "בֶּן", "פָּזִי", "קוֹרִין", "בְּראשׁ", "חֹדֶשׁ.", "קָם", "רִבִּי", "יוֹסֵי", "עִם", "רִבִּי", "יוּדָה", "בֶּן", "פָּזִי.", "אָמַר", "לֵיהּ", "אַתְּ", "שָׁמַעְתָּ", "מֵאָבוּךְ", "הֲדָא", "מִילְתָא.", "אָמַר", "לֵיהּ", "אַבָּא", "לֹא", "הֲוָה", "אָמַר", "כֵּן", "אֶלָּא", "בְּעֵין", "טָב", "עַל", "יְדֵי", "דְּאִינּוּן", "יָדְעִין", "דְּהוּא", "רֵישׁ", "יַרְחָא", "קוֹרִין", "בְּרֹאשׁ", "חֹדֶשׁ.", "הָא", "שְׁאָר", "כָּל", "הַמְּקוֹמוֹת", "קוֹרִין", "בְּרָכוֹת", "וּקְלָלוֹת."]
def paragraph29 : List String := ["יִרְמְיָה", "סַפְרָא", "שָׁאַל", "לְרִבִּי", "יִרְמְיָה", "רֹאשׁ", "חֹדֶשׁ", "שֶׁחָל", "לִהְיוֹת", "בְּשַׁבָּת", "בְּמַה", "קוֹרִין.", "אָמַר", "לֵיהּ", "קוֹרִין", "בְּרֹאשׁ", "חֹדֶשׁ.", "אָמַר", "רִבִּי", "חֶלְבּוֹ", "קוֹמֵי", "רִבִּי", "אַמִּי", "וּמַתְנִיתַא", "אָמְרָה", "כֵן", "לַכֹּל", "מַפְסִיקִין", "לְרָאשֵׁי", "חֱֳדָשִׁים", "לְחֲנוּכָּה", "וּלְפוּרִים."]

def words : List String := paragraph28 ++ paragraph29
abbrev readsNewMoon (newMoon followsYose : Bool) : Bool := newMoon && !followsYose
abbrev interrupts (newMoon hanukkah : Bool) : Bool := newMoon || hanukkah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 2).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «rebbi-yudan-from-kappadokia» then decide ((words.drop 29).take 3 = ["רִבִי", "יוּדָן", "קַפּוֹדָקִיָּא"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 37).take 4 = ["רִבִּי", "יוּדָה", "בֶּן", "פָּזִי"]) else
  if p = «jeremiah-the-scribe» then decide ((words.drop 86).take 2 = ["יִרְמְיָה", "סַפְרָא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 89).take 2 = ["לְרִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-helbo» then decide ((words.drop 104).take 2 = ["רִבִּי", "חֶלְבּוֹ"]) else
  if p = «rabbi-ammi» then decide ((words.drop 107).take 2 = ["רִבִּי", "אַמִּי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rebbi-yudan-from-kappadokia» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «jeremiah-the-scribe» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-helbo» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 2).take 6 = ["רִבִּי", "יוֹסֵי", "אָמַר", "קוֹרִין", "בְּרָכוֹת", "וּקְלָלוֹת."]) ∧
    (readsNewMoon a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rebbi-yudan-from-kappadokia» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «jeremiah-the-scribe» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-helbo» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 112).take 6 = ["לַכֹּל", "מַפְסִיקִין", "לְרָאשֵׁי", "חֱֳדָשִׁים", "לְחֲנוּכָּה", "וּלְפוּרִים."]) ∧
    (interrupts true false = true ∧ interrupts false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NewMoonReadingOnAFastDay
