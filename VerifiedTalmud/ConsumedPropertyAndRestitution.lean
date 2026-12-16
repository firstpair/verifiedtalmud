import VerifiedTalmud.Catalog
/-! 89a:4. Rabbi Abba discusses return in kind. Positive consumption diminishes a positive stock regardless of intention. The verse excepts what the young men ate. Assume consumption did not exceed the quantity taken. No monetary remedy is considered. -/
namespace Talmud.ConsumedPropertyAndRestitution
open Catalog

def words : List String := ["א\"ר", "אבא", "קשה", "גזל", "הנאכל", "שאפילו", "צדיקים", "גמורים", "אינן", "יכולין", "להחזירו", "שנאמר", "(בראשית", "יד,", "כד)", "בלעדי", "רק", "אשר", "אכלו", "הנערים"]

abbrev left590 (taken eaten : Nat) := taken - eaten

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 2 = ["א\"ר", "אבא"]) else
  false

theorem textualCase (t e : Nat) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 2).take 9 = ["קשה", "גזל", "הנאכל", "שאפילו", "צדיקים", "גמורים", "אינן", "יכולין", "להחזירו"]) ∧
    (0 < t → 0 < e → left590 t e < t) := by
  refine ⟨by decide, ?_⟩
  unfold left590
  omega

theorem consequence (t e : Nat) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 15).take 5 = ["בלעדי", "רק", "אשר", "אכלו", "הנערים"]) ∧
    (e ≤ t → t - left590 t e = e) := by
  refine ⟨by decide, ?_⟩
  unfold left590
  omega

end Talmud.ConsumedPropertyAndRestitution
