import VerifiedTalmud.Catalog
/-! 19a:12–13. The first flag marks a task that would incur a sin-offering if done on Shabbat; the second marks Beit Shammai’s decree. Loading the olive-press beam incurs none, so it was not prohibited. The first flag marks a process that continues by itself; the second marks Rabbi Yishmael’s view, which Rabbi Yosei bar Ḥanina names as the source. -/
namespace Talmud.WhatComesOfItselfOnShabbat
open Catalog

def paragraph12 : List String := ["ושוין", "אלו", "ואלו", "שטוענין", "כו':", "מאי", "שנא", "כולהו", "דגזרו", "בהו", "ב\"ש", "ומ\"ש", "קורות", "בית", "הבד", "ועיגולי", "הגת", "דלא", "גזרו", "הנך", "דאי", "עביד", "להו", "בשבת", "מיחייב", "חטאת", "גזרו", "בהו", "ב\"ש", "ע\"ש", "עם", "חשכה", "קורות", "בית", "הבד", "ועיגולי", "הגת", "דאי", "עביד", "להו", "בשבת", "לא", "מיחייב", "חטאת", "לא", "גזרו"]
def paragraph13 : List String := ["מאן", "תנא", "דכל", "מידי", "דאתי", "ממילא", "שפיר", "דמי", "אמר", "רבי", "יוסי", "(בר)", "חנינא", "רבי", "ישמעאל", "היא", "דתנן", "השום", "והבוסר", "והמלילות", "שרסקן", "מבעוד", "יום", "רבי", "ישמעאל", "אומר", "יגמור", "משתחשך", "ורבי", "עקיבא", "אומר"]

def words : List String := paragraph12 ++ paragraph13
abbrev decreed (chatatIfOnShabbat shammaiDecree : Bool) := shammaiDecree && chatatIfOnShabbat
abbrev mayFinish (comesByItself yishmaelView : Bool) := comesByItself && yishmaelView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 56).take 4 = ["יוסי", "(בר)", "חנינא", "רבי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 59).take 3 = ["רבי", "ישמעאל", "היא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 74).take 3 = ["ורבי", "עקיבא", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 9 = ["הנך", "דאי", "עביד", "להו", "בשבת", "מיחייב", "חטאת", "גזרו", "בהו"]) ∧
    (decreed false s = false ∧ decreed true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c y : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 69).take 5 = ["רבי", "ישמעאל", "אומר", "יגמור", "משתחשך"]) ∧
    (mayFinish c y = true ↔ (c = true ∧ y = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases y <;> decide

end Talmud.WhatComesOfItselfOnShabbat
