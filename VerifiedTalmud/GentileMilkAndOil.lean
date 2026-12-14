import VerifiedTalmud.Catalog
/-! 2:8:1. They may not be eaten, but benefit from them is allowed. Rabbi and his court, who permitted the oil, is taken as Rabbi Yehuda Nesia. The flags record a gentile milking and an Israelite watching. -/
namespace Talmud.GentileMilkAndOil
open Catalog

def words : List String := ["משנה:", "אֵילּו", "דְבָרִים", "שֶׁל", "גוֹיִם", "אֲסוּרִין", "וְאֵין", "אִיסּוּרָן", "אִיסּוּר", "הֲנָאָה", "חָלָב", "שֶׁחֲלָבוֹ", "גּוֹי", "וְאֵין", "יִשְׂרָאֵל", "רוֹאֵהוּ", "הַפַּת", "וְהַשֶּׁמֶן", "שֶׁלָּהֶן", "וּשְׁלָקוֹת.", "רִבִּי", "וּבֵית", "דִּינוֹ", "הִתִּירוּ", "בַשָּׁמֶן.", "כְּבָשִׁין", "שֶׁדַּרְכָּן", "לָתֵת", "בָּהֶן", "יַיִן", "וָחוֹמֶץ", "וְטָרִית", "טְרופָה", "וְצִיר", "שֶׁאֵין", "בָּהּ", "דָּגָה", "וְהַחִילֶּק", "וְקוֹרֶט", "שֶׁל", "חִלְתִּית", "וּמֶלַח", "סַלוֹקָנְרִית", "הֲרֵי", "אֵלּוּ", "אֲסוּרִין", "וְאֵין", "אִיסּוּרָן", "אִיסּוּר", "הֲנָאָה:"]

abbrev status (eatingBarred benefitBarred : Bool) := eatingBarred && !benefitBarred
abbrev milkBarred (gentileMilked israeliteSaw : Bool) := gentileMilked && !israeliteSaw

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-nesia-(i)» then decide ((words.drop 20).take 3 = ["רִבִּי", "וּבֵית", "דִּינוֹ"]) else
  false

theorem textualCase (e b : Bool) :
    (inPassage «rabbi-yehudah-nesia-(i)» = true ∧
     (words.drop 1).take 9 = ["אֵילּו", "דְבָרִים", "שֶׁל", "גוֹיִם", "אֲסוּרִין", "וְאֵין", "אִיסּוּרָן", "אִיסּוּר", "הֲנָאָה"]) ∧
    (status e b = true ↔ e = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases b <;> decide

theorem consequence (g s : Bool) :
    (inPassage «rabbi-yehudah-nesia-(i)» = true ∧
     (words.drop 10).take 6 = ["חָלָב", "שֶׁחֲלָבוֹ", "גּוֹי", "וְאֵין", "יִשְׂרָאֵל", "רוֹאֵהוּ"]) ∧
    (milkBarred g s = true ↔ g = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

end Talmud.GentileMilkAndOil
