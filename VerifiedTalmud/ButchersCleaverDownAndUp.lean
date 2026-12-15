import VerifiedTalmud.Catalog
/-! 7b:11–12. The flags mark a downward motion in front of him and behind him. In the first resolution the swing descends in front and rises behind, so one downward motion. Here the cleaver descends both in front of him and behind him, so both motions are downward and he is liable for either; where both rise he is liable for neither. -/
namespace Talmud.ButchersCleaverDownAndUp
open Catalog

def paragraph11 : List String := ["כאן", "בירידה", "שלפניו", "ועליה", "שלאחריו", "כאן", "בעליה", "שלפניו", "וירידה", "שלאחריו"]
def paragraph12 : List String := ["כאן", "בירידה", "שלפניו", "ושל", "אחריו", "כאן", "בעליה", "שלפניו", "ושל", "אחריו."]

def words : List String := paragraph11 ++ paragraph12
abbrev downwardSwings (front back : Bool) : Nat := (if front then 1 else 0) + (if back then 1 else 0)

theorem textualCase  :
    ((words.drop 0).take 5 = ["כאן", "בירידה", "שלפניו", "ועליה", "שלאחריו"]) ∧
    (downwardSwings true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["כאן", "בירידה", "שלפניו", "ושל", "אחריו"]) ∧
    (downwardSwings true true = 2 ∧ downwardSwings false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ButchersCleaverDownAndUp
