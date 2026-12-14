import VerifiedTalmud.Catalog
/-! 63b:9. The passage asks why the statement was not simply attributed to one sage and answers with what Shmuel conveys. Code the two views by flags. Holding like the other means the flags match. -/
namespace Talmud.ShmuelInformsAgreement
open Catalog

def words : List String := ["ונימא", "זו", "דברי", "רשב\"ג", "הא", "קמ\"ל", "שמואל", "דר\"ג", "ברבי", "כרשב\"ג", "סבירא", "ליה"]

abbrev informs (p : Person) : Bool := decide (p = «shmuel-(amora)»)
abbrev agrees (a b : Bool) := a == b

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 3 = ["הא", "קמ\"ל", "שמואל"]) ∧
    (informs «shmuel-(amora)» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 2 = ["סבירא", "ליה"]) ∧
    (agrees a a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ShmuelInformsAgreement
