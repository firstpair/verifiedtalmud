import VerifiedTalmud.Catalog
/-! 55b:19–20. Record human liability first and heavenly liability second. The objection assumes direct liability for damage to a sound wall. Leave the replacement case to the next passage. -/
namespace Talmud.YehoshuasFourCasesAndTheStableWall
open Catalog

def paragraph19 : List String := ["תניא", "אמר", "ר'", "יהושע", "ארבעה", "דברים", "העושה", "אותן", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים", "ואלו", "הן", "הפורץ", "גדר", "בפני", "בהמת", "חבירו", "והכופף", "קמתו", "של", "חבירו", "בפני", "הדליקה", "והשוכר", "עדי", "שקר", "להעיד", "והיודע", "עדות", "לחבירו", "ואינו", "מעיד", "לו:"]
def paragraph20 : List String := ["אמר", "מר", "הפורץ", "גדר", "בפני", "בהמת", "חבירו", "ה\"ד", "אילימא", "בכותל", "בריא", "בדיני", "אדם", "נמי", "ניחייב", "אלא"]

def words : List String := paragraph19 ++ paragraph20
abbrev listed (human heavenly : Bool) := !human && heavenly
abbrev stableObjection (stable : Bool) := listed stable true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase (h d : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 1).take 13 = ["אמר", "ר'", "יהושע", "ארבעה", "דברים", "העושה", "אותן", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים"]) ∧
    (listed h d = true ↔ h = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 16).take 5 = ["הפורץ", "גדר", "בפני", "בהמת", "חבירו"] ∧
     (words.drop 45).take 7 = ["אילימא", "בכותל", "בריא", "בדיני", "אדם", "נמי", "ניחייב"]) ∧
    (stableObjection true = false ∧ listed false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehoshuasFourCasesAndTheStableWall
