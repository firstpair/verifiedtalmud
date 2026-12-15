import VerifiedTalmud.Catalog
/-! 3:9:3. The first flag marks rain, the second ovens left outside. Rain would soften clay ovens left outside, so they were to be brought in before he prayed. The argument is the day of the month. The tradition of the twentieth is read as the twentieth of Adar, assuming a month of 29 days, with Passover on the fifteenth of Nisan; it confirms that the story took place near Passover. -/
namespace Talmud.OnisOvensBeforePassover
open Catalog

def words : List String := ["מַעֲשֶׂה", "שֶׁאָמְרוּ", "לְחוֹנִי", "הַמְעַגֵּל", "הִתְפַּלֵּל", "שֶׁיֵּרְדוּ", "גְשָׁמִים.", "אָמַר", "לָהֶן", "צְאוּ", "וְהַכְנִיסוּ", "תַנּוּרֵי", "פְסָחִים", "בִּשְׁבִיל", "שֶׁלֹּא", "יִמָּקוּ.", "הָדָא", "אָמְרָה.", "עֶרֶב", "פְּסָחִים", "הָיָה.", "וְתַנֵּי", "כֵן.", "בְּעַשְׂרִין", "בֵּיהּ", "צָמוּן", "כָּל", "עַמָּא", "לְמִיטְרָא", "וּנְחַת", "לוֹן."]

abbrev ovensAtRisk (rain ovensOutside : Bool) : Bool := rain && ovensOutside
abbrev daysToPassover (day : Nat) : Nat := (29 - day) + 15

def inPassage (p : Person) : Bool :=
  if p = «choni-hameagel1» then decide ((words.drop 2).take 2 = ["לְחוֹנִי", "הַמְעַגֵּל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «choni-hameagel1» = true ∧
     (words.drop 9).take 6 = ["צְאוּ", "וְהַכְנִיסוּ", "תַנּוּרֵי", "פְסָחִים", "בִּשְׁבִיל", "שֶׁלֹּא"]) ∧
    (ovensAtRisk true o = o ∧ ovensAtRisk false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «choni-hameagel1» = true ∧
     (words.drop 23).take 6 = ["בְּעַשְׂרִין", "בֵּיהּ", "צָמוּן", "כָּל", "עַמָּא", "לְמִיטְרָא"]) ∧
    (daysToPassover 20 = 24) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnisOvensBeforePassover
