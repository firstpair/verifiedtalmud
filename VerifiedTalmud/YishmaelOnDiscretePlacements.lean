import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 53b:6. Compare the two occurrences of around in the cited analogy. Rabbi Yishmael transfers both separation and four placements from the inauguration offering. -/
namespace Talmud.YishmaelOnDiscretePlacements
open Catalog

def words : List String := ["ר'", "ישמעאל", "אומר", "נאמר", "כאן", "סביב", "ונאמר", "להלן", "(ויקרא", "ח,", "טו)", "סביב", "מה", "להלן", "פיסוק", "וארבע", "מתנות", "אף", "כאן", "פיסוק", "וארבע", "מתנות"]

abbrev around352 (separate : Bool) (n : Nat) := separate = true ∧ n = 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 1 = ["ישמעאל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 8).take 3 = ["(ויקרא", "ח,", "טו)"]) else
  false

theorem textualCase  :
    (participant «moses» = true) ∧
    ((inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 9 = ["נאמר", "כאן", "סביב", "ונאמר", "להלן", "(ויקרא", "ח,", "טו)", "סביב"]) ∧
    (words[5]? = some "סביב" ∧ words[11]? = words[5]?)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (participant «moses» = true) ∧
    ((inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 12).take 10 = ["מה", "להלן", "פיסוק", "וארבע", "מתנות", "אף", "כאן", "פיסוק", "וארבע", "מתנות"]) ∧
    (¬ around352 false n ∧ (around352 true n ↔ n = 4))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [around352]

end Talmud.YishmaelOnDiscretePlacements
