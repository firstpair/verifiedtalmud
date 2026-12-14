import VerifiedTalmud.Catalog
/-! 12:6:8. The first flag marks the early Mishnah, the second Rebbi Yose’s reading. On Rav Ḥisda’s reading the view is tied to the early Mishnah. The flags are as before. Rebbi Yose says either view can follow either Mishnah. Rebbi Yose is taken as Rabbi Yose bar Zevida, following the project’s convention for the Amoraic Rebbi Yose of the Jerusalem Talmud; the identification is assumed. -/
namespace Talmud.HalitzahShamefulOrPraiseworthy
open Catalog

def words : List String := ["אִית", "תַּנָּיֵי", "תַנֵּי.", "חֲלִיצָה", "גְנַאי.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "חֲלִיצָה", "שֶׁבַח.", "אָמַר", "רַב", "חִסְדָּא.", "מָאן", "דְּאָמַר.", "חֲלִיצָה", "גְנַאי.", "כְּמִשְׁנָה", "הָרִאשׁוֹנָה.", "מָאן", "דְּאָמַר.", "חֲלִיצָה", "שֶׁבַח.", "כְּמִשְׁנָה", "הָאַחֲרוֹנָה.", "אָמַר", "רִבִּי", "יוֹסֵי.", "אֲפִילוּ", "תֵימַר.", "כָּאן", "וְכָאן", "כְּמִשְׁנָה", "רִאשׁוֹנָה.", "כָּאן", "וְכָאן", "כְּמִשְׁנָה", "אַחֲרוֹנָה.", "מָאן", "דְּאָמַר.", "חֲלִיצָה", "גְנַיי.", "עַל", "יְדֵי", "שֶׁפָּגַם", "דָּבָר", "אֶחָד", "מִן", "הַתּוֹרָה", "יָבוֹא", "וְיִטּוֹל", "פְּגָמוֹ", "וְנִקְרָא", "שְׁמוֹ", "בְיִשְׂרָאֵל", "בֵּית", "חֲלוּץ", "הַנָּעַל.", "וּמָאן", "דְּאָמַר.", "חֲלִיצָה", "שֶׁבַח.", "נֶאֱמַר", "כָּאן", "קִרְיָיה", "וְנֶאֱמַר", "לְהַלָּן", "וְיִקָּרֵא", "בָהֶם", "שְׁמִי.", "מַה", "קִרְיָיה", "שֶׁנֶּאֱמַר", "לְהַלָּן", "שֶׁבַח", "אַף", "כָּאן", "שֶׁבַח."]

abbrev mayCallShameful (earlyMishnah yoseReading : Bool) := yoseReading || earlyMishnah

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 10).take 3 = ["אָמַר", "רַב", "חִסְדָּא."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 25).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 13).take 6 = ["מָאן", "דְּאָמַר.", "חֲלִיצָה", "גְנַאי.", "כְּמִשְׁנָה", "הָרִאשׁוֹנָה."]) ∧
    (mayCallShameful e false = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 30).take 4 = ["כָּאן", "וְכָאן", "כְּמִשְׁנָה", "רִאשׁוֹנָה."]) ∧
    (mayCallShameful e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.HalitzahShamefulOrPraiseworthy
