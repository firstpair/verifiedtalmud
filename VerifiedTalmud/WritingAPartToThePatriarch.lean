import VerifiedTalmud.Catalog
/-! 5:5:1. The first flag selects the Sages’ view, the second marks writing to the Patriarch. On every view a private recipient needs acquisition. Rabbi Yehuda exempts writing to the Patriarch; the Sages require acquisition for both and say the Mishnah names the Patriarch only as the common case. -/
namespace Talmud.WritingAPartToThePatriarch
open Catalog

def words : List String := ["משנה:", "וְאֵי", "זֶהוּ", "דָבָר", "שֶׁלְּעוֹלֵי", "בָבֵל.", "כְּגוֹן", "הַר", "הַבַּיִת", "וְהָעֲזָרוֹת", "וְהַבְּאֵר", "שֶׁבְּאֶמְצַע", "הַדֶּרֶךְ.", "וְאֵי", "זֶהוּ", "דָבָר", "שֶׁלְּאוֹתָהּ", "הָעִיר", "כְּגוֹן", "הָרְחָבָה", "וְהַמֶּרְחָץ", "וּבֵית", "הַכְּנֶסֶת", "וְהַתֵּיבָה", "וְהַסְּפָרִים", "וְהַכּוֹתֵב", "חֶלְקוֹ", "לַנָּשִׂיא.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "אֶחָד", "כּוֹתֵב", "לַנָּשִׂיא", "וְאֶחָד", "כּוֹתֵב", "לַהֶדְיוֹט.", "מַה", "בֵין", "כּוֹתֵב", "לַנָּשִׂיא", "לַכּוֹתֵב", "לַהֶדְיוֹט", "שֶׁהַכּוֹתֵב", "לַנָּשִׂיא", "אֵינוֹ", "צָרִיךְ", "לְזַכּוֹת", "וְהַכּוֹתֵב", "לַהֶדְיוֹט", "צָרִיךְ", "לוֹ", "לְזַכּוֹת.", "וַחֲכָמִים", "אוֹמְרִים", "אֶחָד", "זֶה", "וְאֶחָד", "זֶה", "צְרִיכִין", "לְזַכּוֹת.", "לֹא", "דִבְּרוּ", "בַנָּשִׂיא", "אֶלָּא", "בַהוֹוֶה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "אֵין", "אַנְשֵׁי", "הַגָּלִיל", "צְרִיכִין", "לִכְתּוֹב", "שֶׁכְּבָר", "כָּתְבוּ", "אֲבוֹתָם", "עַל", "יְדֵיהֶם."]

abbrev needsAcquisition (sagesView toPatriarch : Bool) := sagesView || !toPatriarch

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 28).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 48).take 5 = ["וְהַכּוֹתֵב", "לַהֶדְיוֹט", "צָרִיךְ", "לוֹ", "לְזַכּוֹת."]) ∧
    (needsAcquisition s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 53).take 8 = ["וַחֲכָמִים", "אוֹמְרִים", "אֶחָד", "זֶה", "וְאֶחָד", "זֶה", "צְרִיכִין", "לְזַכּוֹת."]) ∧
    (needsAcquisition true p = true ∧ needsAcquisition false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WritingAPartToThePatriarch
