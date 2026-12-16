import VerifiedTalmud.Catalog
/-! 20b:19. The preceding exchange identifies Rabbi Avin bar Ḥiyya as objector and Rabbi Avin bar Kahana as respondent. Under the proposed distinction, a proceeds-only account for every generation assumes none qualifies for direct offering. The inference excluding direct offering continues on 21a. The reply has to posit a whole line of female offspring. A first unfit generation alone leaves the next open. -/
namespace Talmud.TheObjectionFromSuccessiveOffspring
open Catalog

def words : List String := ["איתיביה", "ולדן", "ולד", "ולדן", "עד", "סוף", "כל", "העולם", "יביא", "בדמיהן", "עולה", "בדמיהן", "אין"]

abbrev proceeds936 (fit : Nat → Prop) := ∀ generation, ¬ fit generation

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 0).take 1 = ["איתיביה"]) else
  if p = «rebbi-abbin-b-cahana» then decide ((words.drop 1).take 3 = ["ולדן", "ולד", "ולדן"]) else
  false

theorem textualCase (fit : Nat → Prop) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rebbi-abbin-b-cahana» = true ∧
     (words.drop 0).take 8 = ["איתיביה", "ולדן", "ולד", "ולדן", "עד", "סוף", "כל", "העולם"]) ∧
    ((∃ g, fit g) → ¬ proceeds936 fit) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨g,h⟩ allGen
  exact allGen g h

theorem consequence  :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rebbi-abbin-b-cahana» = true ∧
     (words.drop 8).take 5 = ["יביא", "בדמיהן", "עולה", "בדמיהן", "אין"]) ∧
    (∃ fit : Nat → Prop, ¬ fit 0 ∧ fit 1 ∧ ¬ proceeds936 fit) := by
  refine ⟨by decide, ?_⟩
  refine ⟨fun g => g = 1, by decide, rfl, ?_⟩
  intro allGen
  exact allGen 1 rfl

end Talmud.TheObjectionFromSuccessiveOffspring
