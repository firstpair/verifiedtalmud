import VerifiedTalmud.Catalog
/-! 53a:23. Each class is paired with its own role or station before a common instruction on leaving. Both clauses retain the same words about faces and walking. The verb changes from turning away to moving sideways. -/
namespace Talmud.ThreeGroupsLeavingTheSanctuary
open Catalog

def words : List String := ["וכן", "כהנים", "בעבודתן", "ולוים", "בדוכנן", "וישראל", "במעמדן", "כשהן", "נפטרין", "לא", "היו", "מחזירין", "פניהן", "והולכין", "אלא", "מצדדין", "פניהן", "והולכין"]

abbrev service150 := (words.drop 1).take 6
abbrev rejected150 := (words.drop 11).take 3
abbrev adopted150 := words.drop 15

theorem textualCase  :
    ((words.drop 1).take 6 = ["כהנים", "בעבודתן", "ולוים", "בדוכנן", "וישראל", "במעמדן"]) ∧
    (service150.take 2 = ["כהנים","בעבודתן"] ∧ (service150.drop 2).take 2 = ["ולוים","בדוכנן"] ∧ service150.drop 4 = ["וישראל","במעמדן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["לא", "היו", "מחזירין", "פניהן", "והולכין"] ∧
     (words.drop 14).take 4 = ["אלא", "מצדדין", "פניהן", "והולכין"]) ∧
    (rejected150.head? ≠ adopted150.head? ∧ rejected150.drop 1 = adopted150.drop 1 ∧ adopted150.drop 1 = ["פניהן","והולכין"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeGroupsLeavingTheSanctuary
