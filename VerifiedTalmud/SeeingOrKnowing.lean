import VerifiedTalmud.Catalog
/-! 33b:15. The flags record seeing and knowing. Rabbi Yose the Galilean reads the verse as speaking of testimony that either can sustain. Only the two bases named in the verse are considered. -/
namespace Talmud.SeeingOrKnowing
open Catalog

def words : List String := ["ר'", "יוסי", "הגלילי", "אומר", "הרי", "הוא", "אומר", "(ויקרא", "ה,", "א)", "והוא", "עד", "או", "ראה", "או", "ידע", "בעדות", "המתקיימת", "בראיה", "בלא", "ידיעה", "ובידיעה", "בלא", "ראיה", "הכתוב", "מדבר"]

abbrev sufficient (seeing knowing : Bool) := seeing || knowing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 1).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 16).take 8 = ["בעדות", "המתקיימת", "בראיה", "בלא", "ידיעה", "ובידיעה", "בלא", "ראיה"]) ∧
    (sufficient true false = true ∧ sufficient false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s k : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 12).take 4 = ["או", "ראה", "או", "ידע"]) ∧
    (sufficient s k = false ↔ s = false ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases k <;> decide

end Talmud.SeeingOrKnowing
