import VerifiedTalmud.Catalog
/-! 82a:14. The aligned passage identifies Rabbi Yosei son of Rabbi Hanina. Assume ordinary divorce rules after levirate marriage and no separate impediment. The question presupposes ordinary eligibility for remarriage. A false result means only that this particular inference is unavailable. -/
namespace Talmud.WhyMentionTakingHerBack
open Catalog

def words : List String := ["מחזירה", "פשיטא"]

abbrev resume665 (ordinary agree : Bool) := ordinary && agree

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 0).take 1 = ["מחזירה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 0).take 2 = ["מחזירה", "פשיטא"]) ∧
    (resume665 true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 0).take 2 = ["מחזירה", "פשיטא"]) ∧
    (resume665 o true = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WhyMentionTakingHerBack
