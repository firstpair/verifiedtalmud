import VerifiedTalmud.Catalog
/-! 9a:9–12. NARRATIVE Model support at four stable points, after any reported restoration. The temporary losses are distinct from the final disappearance of all three gifts. -/
namespace Talmud.ThreeSustainers
open Catalog

def words : List String := ["מיתיבי", "ר'", "יוסי", "בר'", "יהודה", "אומר", "שלשה", "פרנסים", "טובים", "עמדו", "לישראל", "אלו", "הן", "משה", "ואהרן", "ומרים", "וג'", "מתנות", "טובות", "ניתנו", "על", "ידם", "ואלו", "הן", "באר", "וענן", "ומן", "באר", "בזכות", "מרים", "עמוד", "ענן", "בזכות", "אהרן", "מן", "בזכות", "משה"]

inductive Gift where | well | cloud | manna deriving DecidableEq
inductive Period where | first | two | one | noneLeft deriving DecidableEq

def initial : Gift → Person
  | .well => «miriam»
  | .cloud => «aaron»
  | .manna => «moses»

abbrev sustains (t : Period) (p : Person) (g : Gift) : Prop :=
  match t with
  | .first => p = initial g
  | .two => (g = .well ∧ (p = «moses» ∨ p = «aaron»)) ∨ (g ≠ .well ∧ p = initial g)
  | .one => p = «moses»
  | .noneLeft => False

theorem matched :
    [(initial .well,words[29]!), (initial .cloud,words[33]!), (initial .manna,words[36]!)] =
    [(«miriam»,"מרים"),(«aaron»,"אהרן"),(«moses»,"משה")] := by decide

theorem uniqueFirst (p : Person) (g h : Gift)
    (a : sustains .first p g) (b : sustains .first p h) : g = h := by
  have k : initial g = initial h := Eq.trans a.symm b
  cases g <;> cases h <;> revert k <;> decide

theorem joint (g : Gift) :
    (sustains .two «aaron» g ∧ sustains .two «moses» g) ↔ g = .well := by
  cases g <;> decide

theorem last (p : Person) (t : Period) :
    (∀ g, sustains t p g) ↔ t = .one ∧ p = «moses» := by
  have ne : «aaron» ≠ «moses» := by decide
  constructor
  · intro h
    have a := h .cloud
    have b := h .manna
    cases t <;> simp [sustains,initial] at * <;> grind
  · rintro ⟨rfl,rfl⟩ g; exact rfl

theorem simultaneous (g : Gift) :
    sustains .one «moses» g ∧ ¬∃ p, sustains .noneLeft p g := by
  simp [sustains]

end Talmud.ThreeSustainers
