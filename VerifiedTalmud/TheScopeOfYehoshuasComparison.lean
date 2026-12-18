import VerifiedTalmud.Catalog
/-! 10b:8–9. The first component tracks Yehoshua’s contrast about height. The second tracks the proposed contrast with the inner service in the two cases under discussion. The response restricts the comparison to external offerings. Only the contrast concerning height remains here. -/
namespace Talmud.TheScopeOfYehoshuasComparison
open Catalog

def paragraph8 : List String := ["אמר", "לו", "ר'", "יהושע", "לא", "אם", "אמרת", "בחטאת", "שכן", "דמה", "למעלה", "ולימא", "ליה", "לא", "אם", "אמרת", "בחטאת", "שכן", "נכנס", "דמה", "לפני", "ולפנים"]
def paragraph9 : List String := ["בחטאות", "החיצונות", "קאמרינן"]

def words : List String := paragraph8 ++ paragraph9
abbrev contrasts1267 (external : Bool) := (true,!external)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 3 = ["שכן", "דמה", "למעלה"] ∧
     (words.drop 17).take 5 = ["שכן", "נכנס", "דמה", "לפני", "ולפנים"]) ∧
    ((contrasts1267 e).2 = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 22).take 3 = ["בחטאות", "החיצונות", "קאמרינן"]) ∧
    (contrasts1267 true = (true,false) ∧ (contrasts1267 true).1 = (contrasts1267 false).1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheScopeOfYehoshuasComparison
