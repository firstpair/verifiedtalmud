import VerifiedTalmud.Catalog
/-! 6:5:1. The first flag marks the view of Rebbi (Rabbi Yehuda HaNasi), the second such a tooth. Rebbi permits it, the Sages forbid it. The first flag marks that she put it in before the Sabbath, the second that it fell out. If it fell out she may not put it back. -/
namespace Talmud.GoldToothOnTheSabbath
open Catalog

def words : List String := ["משנה:", "יוֹצְאָה", "אִשָּׁה", "בְחוּטֵי", "שֵׂיעָר", "בֵּין", "מִשֶּׁלָּהּ", "בֵּין", "מִשֶּׁל", "חֲבֶירְתָּהּ", "בֵּין", "מִשֶּׁל", "בְּהֵמָה", "וּבַטּוֹטֶפֶת", "וּבַסַּנְבּוּטִין", "בִּזְמַן", "שֶׁהֵן", "תְּפוּרִין", "וּבַכָּבוּל", "וּבְפֵיאָה", "נָכְרִית", "בֶּחָצֵר", "וּבְמוֹךְ", "שֶׁבְּאָזְנָהּ", "וּבְמוֹךְ", "שֶׁבְּסַנְדָּלָהּ", "וּבְמוֹךְ", "שֶׁהִתְקִינָה", "לְנִידָּתָהּ.", "בַּפִלְפֵּל", "וּבְגַרְגִּר", "מֶלַח", "וּבְכָל", "דָּבָר", "שֶׁתִּתֵּן", "לְתוֹךְ", "פִּיהָ", "וּבִלְבַד", "שֶׁלֹּא", "תִתֵּן", "בַּתְּחִילָה", "בַּשַּׁבָּת.", "וְאִם", "נָפַל", "לֹא", "תַחֲזִיר.", "שֵׁן", "תּוֹתֶבֶת", "וְשֵׁן", "שֶׁל", "זָהָב", "רִבִּי", "מַתִּיר.", "וַחֲכָמִים", "אוֹסְרִין:"]

abbrev mayGoOut (rebbiView goldTooth : Bool) : Bool := !goldTooth || rebbiView
abbrev mayKeep (putBefore fellOut : Bool) : Bool := putBefore && !fellOut

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 48).take 4 = ["וְשֵׁן", "שֶׁל", "זָהָב", "רִבִּי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 46).take 6 = ["שֵׁן", "תּוֹתֶבֶת", "וְשֵׁן", "שֶׁל", "זָהָב", "רִבִּי"]) ∧
    (mayGoOut r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 42).take 3 = ["וְאִם", "נָפַל", "לֹא"]) ∧
    (mayKeep b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GoldToothOnTheSabbath
