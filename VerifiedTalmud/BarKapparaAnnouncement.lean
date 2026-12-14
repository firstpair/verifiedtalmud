import VerifiedTalmud.Catalog
/-! 12:3:5. The flag records whether a person announced that Rabbi had died. A true flag means the crowd itself spoke the words. Bar Kappara is then not the one who said them. -/
namespace Talmud.BarKapparaAnnouncement
open Catalog

def words : List String := ["צִיפּוֹרַיָיא", "אָמְרִין.", "מָאן", "דַּאֲמַר", "לָן", "דְּמִיתְ", "רִבִּי.", "אֲנָן", "קְטָלִין", "לֵיהּ.", "אֲדִיק", "לְהוֹן", "בַּר", "קַפָּרָא.", "רֵישֵׁיהּ", "מְכַוסֵּיי", "מָאנוֹי", "מְבַזְּעִין.", "אֲמַר", "לוֹן.", "יְצוֹקִים", "וְאֶרְאֶלִּים", "תְּפָשׂוּן", "בַּלּוּחוֹת", "וְגָבְרָה", "יָדָן", "שֶׁלָּאֶרְאֶלִּים", "וְחָטְפוּ", "אֶת", "הַלּוּחוֹת.", "אָמְרוּ", "לֵיהּ.", "דְּמָךְ", "רִבִּי.", "אֲמַר", "לוֹן.", "אַתּוּן", "אָמְרִתוֹן.", "וְקָרְעוֹן.", "וְאָזִיל", "קָלָה", "לְקָרְעִיוּ", "לְגַו", "פִּתְתָה", "מַהֲלָךְ", "תְּלָתָא", "מִילִין."]

abbrev atRisk (saidIt : Bool) := saidIt

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 12).take 2 = ["בַּר", "קַפָּרָא."]) else
  if p = «rabi» then decide ((words.drop 5).take 2 = ["דְּמִיתְ", "רִבִּי."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 2).take 8 = ["מָאן", "דַּאֲמַר", "לָן", "דְּמִיתְ", "רִבִּי.", "אֲנָן", "קְטָלִין", "לֵיהּ."]) ∧
    (atRisk s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 30).take 8 = ["אָמְרוּ", "לֵיהּ.", "דְּמָךְ", "רִבִּי.", "אֲמַר", "לוֹן.", "אַתּוּן", "אָמְרִתוֹן."]) ∧
    (atRisk (!c) = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BarKapparaAnnouncement
