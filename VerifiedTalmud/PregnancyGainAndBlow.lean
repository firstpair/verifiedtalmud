import VerifiedTalmud.Catalog
/-! 49a:13–14. A true flag marks the increase in value due to pregnancy. He extends liability to any place from which the bruise reaches the fetus. A hand or a foot is excluded. -/
namespace Talmud.PregnancyGainAndBlow
open Catalog

def paragraph13 : List String := ["ורבנן", "דאמרי", "שבח", "ולדות", "נמי", "לבעל", "מאי", "טעמא", "כדתנן", "ממשמע", "שנאמר", "(שמות", "כא,", "כב)", "ויצאו", "ילדיה", "איני", "יודע", "שהיא", "הרה", "מה", "ת\"ל", "הרה", "לומר", "לך", "שבח", "הריון", "לבעל"]
def paragraph14 : List String := ["ורשב\"ג", "האי", "הרה", "מאי", "דריש", "ביה", "מבעי", "ליה", "לכדתניא", "ר\"א", "בן", "יעקב", "אומר", "לעולם", "אינו", "חייב", "עד", "שיכנה", "כנגד", "בית", "ההריון", "אמר", "רב", "פפא", "לא", "תימא", "כנגד", "בית", "הריון", "ממש", "אלא", "כל", "היכא", "דסליק", "ביה", "שיחמא", "לולד", "לאפוקי", "יד", "ורגל", "דלא:"]

def words : List String := paragraph13 ++ paragraph14
abbrev toHusband (pregnancyGain : Bool) := pregnancyGain
abbrev qualifies (p : Person) : Bool := decide (p = «rav-pappa»)
abbrev liable (reachesFetus : Bool) := reachesFetus

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 51).take 1 = ["פפא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 25).take 3 = ["שבח", "הריון", "לבעל"]) ∧
    (toHusband g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 65).take 4 = ["לאפוקי", "יד", "ורגל", "דלא:"]) ∧
    (qualifies «rav-pappa» = true ∧ liable false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PregnancyGainAndBlow
