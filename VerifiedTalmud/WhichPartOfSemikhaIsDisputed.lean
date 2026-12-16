import VerifiedTalmud.Catalog
/-! 16b:13. The aligned text identifies Rabbi Yohanan’s clarification. Both sides require placing hands on the obligatory peace offering in this reading. The second field records whether the rabbinic restriction permits performing the act on the Festival. -/
namespace Talmud.WhichPartOfSemikhaIsDisputed
open Catalog

def words : List String := ["הא", "נמי", "פשיטא", "לאפוקי", "ממאן", "דאמר", "בסמיכה", "גופה", "פליגי", "קא", "משמע", "לן", "בשבות", "הוא", "דפליגי"]

abbrev positions578 (allows : Bool) := (true, allows)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 3 = ["קא", "משמע", "לן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 6 = ["לאפוקי", "ממאן", "דאמר", "בסמיכה", "גופה", "פליגי"]) ∧
    ((positions578 a).1 = (positions578 b).1) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 3 = ["בשבות", "הוא", "דפליגי"]) ∧
    (positions578 a ≠ positions578 b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WhichPartOfSemikhaIsDisputed
