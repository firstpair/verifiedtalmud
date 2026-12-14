import VerifiedTalmud.Catalog
/-! 109b:8–9. The first flag marks a gift in which the priest already has a share (the robbed convert’s property, owed to his watch), the second one that has entered his possession. Teruma, where he has no share, is his once it enters; Rabbi Natan argues that where he has a share he keeps it all the more. The flags mark the priest’s share and the other priests’ share. In robbery of a convert every priest of the watch has the same share as the robber, so the robber does not keep it: it is divided among all his brethren. -/
namespace Talmud.RobbedConvertNotKeptByThePriest
open Catalog

def paragraph8 : List String := ["רבי", "נתן", "אומר", "בלשון", "אחר", "ומה", "דבר", "שאין", "לו", "חלק", "בו", "עד", "שיכנס", "ברשותו", "כשיכנס", "לרשותו", "אינו", "יכול", "להוציאו", "מידו", "דבר", "שיש", "לו", "חלק", "בו", "עד", "שלא", "יכנס", "ברשותו", "משנכנס", "לרשותו", "אינו", "דין", "דאין", "אחר", "יכול", "להוציאו", "מידו"]
def paragraph9 : List String := ["לא", "אם", "אמרת", "בדבר", "שאין", "לו", "חלק", "בו", "שכשם", "שאין", "לו", "חלק", "בו", "כך", "אין", "לאחרים", "חלק", "בו", "תאמר", "בגזל", "שכשם", "שיש", "לו", "חלק", "בו", "כך", "יש", "לאחרים", "חלק", "בו", "אלא", "גזילו", "יוצא", "מתחת", "ידו", "ומתחלק", "לכל", "אחיו", "הכהנים"]

def words : List String := paragraph8 ++ paragraph9
abbrev natanKeeps (share entered : Bool) := entered || share
abbrev rejoinderKeeps (share othersShare : Bool) := share && !othersShare

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 0).take 3 = ["רבי", "נתן", "אומר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 33).take 5 = ["דאין", "אחר", "יכול", "להוציאו", "מידו"]) ∧
    (natanKeeps true e = true ∧ (natanKeeps false e = true ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s a b : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 73).take 4 = ["ומתחלק", "לכל", "אחיו", "הכהנים"]) ∧
    (rejoinderKeeps s s = false ∧ (rejoinderKeeps a b = true ↔ a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> cases b <;> decide

end Talmud.RobbedConvertNotKeptByThePriest
