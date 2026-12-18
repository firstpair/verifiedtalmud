import VerifiedTalmud.Catalog
/-! 111b:6. The aligned text identifies Elazar speaking to his teacher Yoḥanan. Represent the objection by assuming that literal attachment requires physical access and that such access is excluded. This paragraph poses the question. Keep the alternative unspecified here, since its explanation follows in the next paragraph. -/
namespace Talmud.ElazarsQuestionAboutCleaving
open Catalog

def words : List String := ["כיון", "דחזייה", "דקמצטער", "א\"ל", "רבי", "מצאתי", "להן", "תקנה", "מן", "התורה", "(דברים", "ד,", "ד)", "ואתם", "הדבקים", "בה'", "אלהיכם", "חיים", "כולכם", "היום", "וכי", "אפשר", "לדבוקי", "בשכינה", "והכתיב", "(דברים", "ד,", "כד)", "כי", "ה'", "אלהיך", "אש", "אוכלה"]

abbrev challenge1234 (literal accessible : Prop) := (literal → accessible) ∧ ¬ accessible
abbrev remedy1234 (literal other : Prop) := literal ∨ other

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 1 = ["מצאתי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["רבי"]) else
  false

theorem textualCase (l a : Prop) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 7 = ["ואתם", "הדבקים", "בה'", "אלהיכם", "חיים", "כולכם", "היום"] ∧
     (words.drop 20).take 4 = ["וכי", "אפשר", "לדבוקי", "בשכינה"]) ∧
    (challenge1234 l a → ¬ l) := by
  refine ⟨by decide, ?_⟩
  intro h hl
  exact h.2 (h.1 hl)

theorem consequence (l a o : Prop) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["מצאתי", "להן", "תקנה", "מן", "התורה"] ∧
     (words.drop 28).take 5 = ["כי", "ה'", "אלהיך", "אש", "אוכלה"]) ∧
    (challenge1234 l a → remedy1234 l o → o) := by
  refine ⟨by decide, ?_⟩
  intro h r
  exact Or.resolve_left r (fun hl => h.2 (h.1 hl))

end Talmud.ElazarsQuestionAboutCleaving
