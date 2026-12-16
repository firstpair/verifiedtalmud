import VerifiedTalmud.Catalog
/-! 120b:12. The question supposes that permission for indirect action under agitation carries over to the case without that agitation. Together with permission in the fire case it rules out a ban on indirect erasure. The subsequent explanation assigns the covering an independent purpose of respect. An obligation to cover can therefore coexist with both permissions. -/
namespace Talmud.TheChallengeFromIndirectExtinguishing
open Catalog

def words : List String := ["אי", "הכי", "קשיא", "דרבנן", "אדרבנן", "ומה", "התם", "דאדם", "בהול", "על", "ממונו", "שרי", "הכא", "לא", "כל", "שכן"]

abbrev inference876 (fire erase : Prop) := fire → erase

theorem textualCase (fire erase : Prop) :
    ((words.drop 5).take 11 = ["ומה", "התם", "דאדם", "בהול", "על", "ממונו", "שרי", "הכא", "לא", "כל", "שכן"]) ∧
    (inference876 fire erase → fire → ¬ erase → False) := by
  refine ⟨by decide, ?_⟩
  exact fun h f n => n (h f)

theorem consequence  :
    ((words.drop 0).take 5 = ["אי", "הכי", "קשיא", "דרבנן", "אדרבנן"]) ∧
    (∃ fire erase cover : Prop, inference876 fire erase ∧ fire ∧ erase ∧ cover) := by
  refine ⟨by decide, ?_⟩
  exact ⟨True, True, True, id, trivial, trivial, trivial⟩

end Talmud.TheChallengeFromIndirectExtinguishing
