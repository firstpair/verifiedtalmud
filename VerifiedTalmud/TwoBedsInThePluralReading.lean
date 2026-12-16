import VerifiedTalmud.Catalog
/-! 55b:8. The preceding discussion supplies Reuben and his father Jacob. Aḥerim count a bed of the Divine Presence and one of Jacob. Both roles are required for two. The proposed plural reading of Genesis 49:4 motivates the two-role interpretation. In this model the singular count leaves exactly one role out. -/
namespace Talmud.TwoBedsInThePluralReading
open Catalog

def words : List String := ["אחרים", "אומרים", "שתי", "מצעות", "בלבל", "אחת", "של", "שכינה", "ואחת", "של", "אביו", "והיינו", "דכתיב", "(בראשית", "מט,", "ד)", "אז", "חללת", "יצועי", "עלה", "(אל", "תקרי", "יצועי", "אלא", "יצועיי)"]

abbrev beds846 (presence father : Bool) : Nat := presence.toNat + father.toNat

def inPassage (p : Person) : Bool :=
  if p = «reuben» then decide ((words.drop 4).take 1 = ["בלבל"]) else
  if p = «jacob» then decide ((words.drop 10).take 1 = ["אביו"]) else
  false

theorem textualCase (presence father : Bool) :
    (inPassage «reuben» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 2).take 9 = ["שתי", "מצעות", "בלבל", "אחת", "של", "שכינה", "ואחת", "של", "אביו"]) ∧
    (beds846 presence father = 2 ↔ presence = true ∧ father = true) := by
  refine ⟨by decide, ?_⟩
  cases presence <;> cases father <;> decide

theorem consequence (presence father : Bool) :
    (inPassage «reuben» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 20).take 5 = ["(אל", "תקרי", "יצועי", "אלא", "יצועיי)"]) ∧
    (beds846 presence father = 1 ↔ presence ≠ father) := by
  refine ⟨by decide, ?_⟩
  cases presence <;> cases father <;> decide

end Talmud.TwoBedsInThePluralReading
