import VerifiedTalmud.Catalog
/-! 3:2:3. A true flag marks Rabbi Abun, who refers it to the scribe’s livelihood. The first explanation, which Rabbi Shabtai reports, refers it to the daughters of Israel. The flag marks a document that is valid. Rabbi Shmuel bar Rav Yitzḥak says the explanation would suit only an invalid one. -/
namespace Talmud.ScribeOrdinanceReasons
open Catalog

def words : List String := ["מָהוּ", "מִפְּנֵי", "הַתַּקָּנָה.", "רִבִּי", "שַׁבָּתַי", "בְשֵׁם", "חִזְקִיָּה.", "מִפְּנֵי", "תַּקָּנַת", "בְּנוֹת", "יִשְׂרָאֵל", "שֶׁלֹּא", "יְהוּ", "מְצוּיוֹת", "לְהִתְגָּרֵשׁ.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "שָׁאַל", "לְרִבִּי", "חִיָיה", "בַּר", "בָּא.", "כָּשֵׁר", "וְאַתְּ", "אָמַר", "אָכֵן.", "אִין", "תֵּימַר", "פָּסוּל", "וְיֵאוּת.", "מַאי", "כְדוֹן.", "אָמַר", "רִבִּי", "אָבוּן.", "מִפְּנֵי", "תַּקָּנַת", "הַלִּיבֶּלָּר.", "כְּדֵי", "שֶׁיְּהוּ", "חַיָיו", "מְצוּיִין", "לוֹ."]

abbrev forScribe (abun : Bool) := abun
abbrev fits (valid : Bool) := !valid

def inPassage (p : Person) : Bool :=
  if p = «rebbi-sabbatai» then decide ((words.drop 4).take 1 = ["שַׁבָּתַי"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 16).take 4 = ["שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 22).take 3 = ["חִיָיה", "בַּר", "בָּא."]) else
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 37).take 1 = ["אָבוּן."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rebbi-sabbatai» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 7).take 8 = ["מִפְּנֵי", "תַּקָּנַת", "בְּנוֹת", "יִשְׂרָאֵל", "שֶׁלֹּא", "יְהוּ", "מְצוּיוֹת", "לְהִתְגָּרֵשׁ."] ∧
     (words.drop 38).take 3 = ["מִפְּנֵי", "תַּקָּנַת", "הַלִּיבֶּלָּר."]) ∧
    (forScribe a ≠ forScribe b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (v : Bool) :
    (inPassage «rebbi-sabbatai» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 29).take 4 = ["אִין", "תֵּימַר", "פָּסוּל", "וְיֵאוּת."]) ∧
    (fits v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ScribeOrdinanceReasons
