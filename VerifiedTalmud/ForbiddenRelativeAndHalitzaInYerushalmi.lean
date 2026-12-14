import VerifiedTalmud.Catalog
/-! 1:1:14. The first flag marks a widow who is a forbidden relative of the levir; the second an extra verse requiring ḥalîṣah. Without that verse she would need no ḥalîṣah. The word Crispus after Rebbi Ayvu bar Naggari is not linked, since it is unclear whether it names a second person. “His sister-in-law, his sister-in-law” supplies the extra verse, so ḥalîṣah is required in either case. -/
namespace Talmud.ForbiddenRelativeAndHalitzaInYerushalmi
open Catalog

def words : List String := ["רִבִּי", "אַיְיבוּ", "בַּר", "נַגָּרִי", "קְרִיסִפּי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "לֹא", "תִהְיֶה", "אֵשֶׁת", "הַמֵּת", "הַחוּצָה", "לְאִישׁ", "זָר.", "זוֹ", "אִשָּׁה", "שֶׁהִיא", "זָרָה", "לוֹ.", "אָמְרָה", "הַתּוֹרָה.", "לֹא", "תִהְיֶה", "לוֹ", "לְאִשָּׁה", "אֲפִילוּ", "מִצְוָה.", "מֵעַתָּה", "לֹא", "תְהֵא", "צְרִיכָה", "חֲלִיצָה.", "אָמַר", "רִבִּי", "יִרְמְיָה.", "יְבִמְתּוֹ", "יְבִמְתּוֹ.", "הַתּוֹרָה", "רִיבְתָה", "בַּחֲלִיצָה.", "אִי", "יְבִמְתּוֹ", "יְבִמְתּוֹ", "הַתּוֹרָה", "רִיבְתָה", "בַּיִיבּוּם.", "תַּנִּי", "רִבִּי", "יִשְׁמָעֵאל.", "מָאֵן", "יַבְּמִי.", "זוֹ", "שֶׁמִּיאֵן", "יַבְּמִי.", "לֹא", "שֶׁמֵּיאֵינוֹ", "שָׁמַיִם.", "מֵעַתָּה", "לֹא", "תְהֵא", "צְרִיכָה", "חֲלִיצָה.", "הֲוֵוי", "צוֹרְכָה", "לְהֵין", "דְאָמַר", "רִבִּי", "יִרְמְיָה.", "יְבִמְתּוֹ", "יְבִמְתּוֹ.", "הַתּוֹרָה", "רִיבְתָה", "בַּחֲלִיצָה."]

abbrev needsHalitza (forbiddenRelative extraVerse : Bool) := !forbiddenRelative || extraVerse

def inPassage (p : Person) : Bool :=
  if p = «rebbi-ayvu-b-naggari» then decide ((words.drop 0).take 4 = ["רִבִּי", "אַיְיבוּ", "בַּר", "נַגָּרִי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 35).take 3 = ["אָמַר", "רִבִּי", "יִרְמְיָה."]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 49).take 3 = ["תַּנִּי", "רִבִּי", "יִשְׁמָעֵאל."]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rebbi-ayvu-b-naggari» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 24).take 6 = ["לֹא", "תִהְיֶה", "לוֹ", "לְאִשָּׁה", "אֲפִילוּ", "מִצְוָה."]) ∧
    (needsHalitza true x = x ∧ needsHalitza false x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (f : Bool) :
    (inPassage «rebbi-ayvu-b-naggari» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 40).take 3 = ["הַתּוֹרָה", "רִיבְתָה", "בַּחֲלִיצָה."]) ∧
    (needsHalitza f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ForbiddenRelativeAndHalitzaInYerushalmi
