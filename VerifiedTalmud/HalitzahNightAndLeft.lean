import VerifiedTalmud.Catalog
/-! 12:2:1. A true flag marks Rabbi Eliezer and a false flag the first view. On the left foot the positions are reversed. -/
namespace Talmud.HalitzahNightAndLeft
open Catalog

def words : List String := ["משנה:", "חָלְצָה", "בְסַנְדָּל", "שֶׁאֵינוֹ", "שֶׁלּוֹ", "בְסַנְדָּל", "שֶׁלְּעֵץ", "אוֹ", "בְשֶׁלַּשְּׂמֹאל", "בָּיָּמִין", "חֲלִיצָתָהּ", "כְּשֵׁרָה.", "חָלְצָה", "בְגָדוֹל", "שֶׁהוּא", "יָכוֹל", "לְהַלֵּךְ", "בּוֹ", "אוֹ", "בְקָטָן", "שֶׁהוּא", "חוֹפֶה", "רוֹב", "רַגְלוֹ", "חֲלִיצָתָהּ", "כְּשֵׁרָה.", "חָלְצָה", "בַלַּיְלָה", "חֲלִיצָתָהּ", "כְּשֵׁירָה.", "רִבִּי", "לִיעֶזֶר", "פּוֹסֵל.", "בַּשְּׂמֹאל", "חֲלִיצָתָהּ", "פְּסוּלָה", "וְרִבִּי", "לִיעֶזֶר", "מַכְשִׁיר."]

abbrev validNight (eliezer : Bool) := !eliezer
abbrev validLeft (eliezer : Bool) := eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 31).take 1 = ["לִיעֶזֶר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 26).take 7 = ["חָלְצָה", "בַלַּיְלָה", "חֲלִיצָתָהּ", "כְּשֵׁירָה.", "רִבִּי", "לִיעֶזֶר", "פּוֹסֵל."]) ∧
    (validNight e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 33).take 6 = ["בַּשְּׂמֹאל", "חֲלִיצָתָהּ", "פְּסוּלָה", "וְרִבִּי", "לִיעֶזֶר", "מַכְשִׁיר."]) ∧
    (validLeft e ≠ validNight e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.HalitzahNightAndLeft
