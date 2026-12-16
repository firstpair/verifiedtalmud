import VerifiedTalmud.Catalog
/-! 30a:12. In Akiva’s reading only actually counted days enter the total. Fewer than seven counted days always leave a positive balance. For an unfinished sequence each additional counted day reduces the balance by one. -/
namespace Talmud.AkivasRequirementOfAnActualCount
open Catalog

def words : List String := ["הא", "מני", "ר\"ע", "היא", "דאמר", "בעינן", "ספורים", "בפנינו"]

abbrev needed125 (counted : Nat) := 7 - counted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 8 = ["הא", "מני", "ר\"ע", "היא", "דאמר", "בעינן", "ספורים", "בפנינו"]) ∧
    (needed125 n > 0 ↔ n < 7) := by
  refine ⟨by decide, ?_⟩
  unfold needed125
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 3 = ["בעינן", "ספורים", "בפנינו"]) ∧
    (n < 7 → needed125 (n+1) + 1 = needed125 n) := by
  refine ⟨by decide, ?_⟩
  unfold needed125
  omega

end Talmud.AkivasRequirementOfAnActualCount
