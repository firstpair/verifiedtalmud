import VerifiedTalmud.Catalog
/-! 25b:4–6. True inputs represent objections treated as decisive. List the first calf account, blessings and curses, then warnings and punishments. Fix the first reply. Compare proposed grounds for withholding translation with the reported rulings. -/
namespace Talmud.TranslationDespiteThreeConcerns
open Catalog

def paragraph4 : List String := ["מעשה", "עגל", "הראשון", "נקרא", "ומתרגם", "פשיטא", "מהו", "דתימא", "ליחוש", "לכבודן", "של", "ישראל", "קמ\"ל", "כל", "שכן", "דניחא", "להו", "דהויא", "להו", "כפרה"]
def paragraph5 : List String := ["קללות", "וברכות", "נקרין", "ומתרגמין", "פשיטא", "מהו", "דתימא", "ניחוש", "דלמא", "פייגא", "דעתייהו", "דצבורא", "קמ\"ל"]
def paragraph6 : List String := ["אזהרות", "ועונשין", "נקרין", "ומתרגמין", "פשיטא", "מהו", "דתימא", "ניחוש", "דלמא", "אתו", "למעבד", "מיראה", "קמ\"ל"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev translateList (honor discouragement fear : Bool) := [!honor, !discouragement, !fear]

theorem textualCase (d f : Bool) :
    ((words.drop 0).take 5 = ["מעשה", "עגל", "הראשון", "נקרא", "ומתרגם"] ∧
     (words.drop 15).take 5 = ["דניחא", "להו", "דהויא", "להו", "כפרה"]) ∧
    ((translateList false d f).head? = some true ∧ (translateList false d f).tail = (translateList true d f).tail) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

theorem consequence (d f : Bool) :
    ((words.drop 20).take 4 = ["קללות", "וברכות", "נקרין", "ומתרגמין"] ∧
     (words.drop 33).take 4 = ["אזהרות", "ועונשין", "נקרין", "ומתרגמין"]) ∧
    (translateList false d f = [true,true,true] ↔ d = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

end Talmud.TranslationDespiteThreeConcerns
