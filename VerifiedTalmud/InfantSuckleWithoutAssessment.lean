import VerifiedTalmud.Catalog
/-! 114a:9–10. The first flag marks an adult, the second that experts assessed his danger. Because of danger it is allowed; an adult needs an assessment. Rav Huna son of Rav Yehoshua: an ordinary infant is in danger without milk, so it may suckle without assessment. -/
namespace Talmud.InfantSuckleWithoutAssessment
open Catalog

def paragraph9 : List String := ["קתני", "מיהא", "אין", "חוששין", "ביונק", "שקץ", "התם", "משום", "סכנה", "אי", "הכי", "גדול", "נמי"]
def paragraph10 : List String := ["גדול", "בעי", "אומדנא", "קטן", "נמי", "ליבעי", "אומדנא", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "סתם", "תינוק", "מסוכן", "אצל", "חלב:"]

def words : List String := paragraph9 ++ paragraph10
abbrev maySuckle (adult assessed : Bool) : Bool := !adult || assessed

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 21).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 6).take 3 = ["התם", "משום", "סכנה"]) ∧
    (maySuckle a s = true ↔ a = false ∨ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 26).take 3 = ["סתם", "תינוק", "מסוכן"]) ∧
    (maySuckle false false = true ∧ maySuckle true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InfantSuckleWithoutAssessment
