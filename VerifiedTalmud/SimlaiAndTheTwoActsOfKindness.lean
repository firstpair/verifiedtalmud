import VerifiedTalmud.Catalog
/-! 14a:6. Rabbi Simlai pairs clothing Adam and his wife with burial. Restricting the classification to the two cited examples, the shared description at the two ends does not imply that the actions are the same. Two sequences agreeing on the cited first and last acts may disagree about an intervening act. Treating the endpoints alike gives no rule for every intermediate case. -/
namespace Talmud.SimlaiAndTheTwoActsOfKindness
open Catalog

def words : List String := ["דרש", "ר'", "שמלאי", "תורה", "תחלתה", "גמילות", "חסדים", "וסופה", "גמילות", "חסדים", "תחילתה", "גמילות", "חסדים", "דכתיב", "ויעש", "ה'", "אלהים", "לאדם", "ולאשתו", "כתנות", "עור", "וילבישם", "וסופה", "גמילות", "חסדים", "דכתיב", "ויקבר", "אותו", "בגיא"]

inductive Act where
 | clothe | bury | other
 deriving DecidableEq
def kindness (x : Act) := x != .other
def framed (a b : Act) := kindness a && kindness b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simlai» then decide ((words.drop 2).take 1 = ["שמלאי"]) else
  if p = «adam» then decide ((words.drop 17).take 1 = ["לאדם"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-simlai» = true ∧
     inPassage «adam» = true ∧
     (words.drop 3).take 7 = ["תורה", "תחלתה", "גמילות", "חסדים", "וסופה", "גמילות", "חסדים"] ∧
     (words.drop 17).take 5 = ["לאדם", "ולאשתו", "כתנות", "עור", "וילבישם"] ∧
     (words.drop 26).take 3 = ["ויקבר", "אותו", "בגיא"]) ∧
    (framed .clothe .bury = true ∧ Act.clothe ≠ Act.bury ∧ ∀ a b, framed a b = true → a ≠ b → (a = .clothe ∧ b = .bury) ∨ (a = .bury ∧ b = .clothe)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide,by decide,?_⟩; intro a b; cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-simlai» = true ∧
     inPassage «adam» = true ∧
     (words.drop 10).take 3 = ["תחילתה", "גמילות", "חסדים"] ∧
     (words.drop 22).take 7 = ["וסופה", "גמילות", "חסדים", "דכתיב", "ויקבר", "אותו", "בגיא"]) ∧
    (¬ ∃ f : Act → Act → Bool, ∀ m, f .clothe .bury = kindness m) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have k := (h .clothe).symm.trans (h .other); contradiction

end Talmud.SimlaiAndTheTwoActsOfKindness
