import VerifiedTalmud.Catalog
/-! 100a:8–9. The first flag marks light in the east, the second that it reached as far as Hebron. Mattathias ben Samuel has the watcher announce that the whole east is lit as far as Hebron. The first flag marks that the east looked lit, the second that the light was moonlight. Once moonlight rose and they thought the east was lit, slaughtered the daily offering, and had to take it out to be burned. -/
namespace Talmud.DawnLightToHebron
open Catalog

def paragraph8 : List String := ["גמ׳", "תנן", "התם", "אמר", "להם", "הממונה", "צאו", "וראו", "אם", "הגיע", "זמן", "שחיטה", "אם", "הגיע", "הרואה", "אומר", "ברקאי", "מתתיא", "בן", "שמואל", "אומר", "האיר", "פני", "כל", "המזרח", "עד", "שבחברון", "והוא", "אומר", "הן"]
def paragraph9 : List String := ["ולמה", "הוצרכו", "לכך", "שפעם", "אחת", "עלה", "מאור", "הלבנה", "ודימו", "שהאיר", "מזרח", "שחטו", "את", "התמיד", "והוציאוהו", "לבית", "השריפה"]

def words : List String := paragraph8 ++ paragraph9
abbrev slaughterTime (lightInEast reachedHebron : Bool) := lightInEast && reachedHebron
abbrev trueDawn (eastLit moonlight : Bool) := eastLit && !moonlight

def inPassage (p : Person) : Bool :=
  if p = «mathatias-b-samuel» then decide ((words.drop 17).take 3 = ["מתתיא", "בן", "שמואל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «mathatias-b-samuel» = true ∧
     (words.drop 21).take 6 = ["האיר", "פני", "כל", "המזרח", "עד", "שבחברון"]) ∧
    (slaughterTime true true = true ∧ slaughterTime true false = false ∧ slaughterTime false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (m : Bool) :
    (inPassage «mathatias-b-samuel» = true ∧
     (words.drop 33).take 5 = ["שפעם", "אחת", "עלה", "מאור", "הלבנה"]) ∧
    (trueDawn true false = true ∧ trueDawn true true = false ∧ trueDawn false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.DawnLightToHebron
