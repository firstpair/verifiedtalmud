import VerifiedTalmud.Catalog
/-! 45a:15. The first reply disputes the scope of the comparison with Yusteni’s report at 45a:9–10. Formalize the argument’s structure without adopting the verse’s characterization of a people. The second reply sets aside the report itself. This leaves the scope question undecided and makes no finding about Yusteni’s truthfulness. -/
namespace Talmud.TwoRepliesToYustenisAccount
open Catalog

def words : List String := ["איבעית", "אימא", "(יחזקאל", "כג,", "כ)", "אשר", "בשר", "חמורים", "בשרם", "ואיבעית", "אימא", "(תהלים", "קמד,", "ח)", "אשר", "פיהם", "דבר", "שוא", "וימינם", "ימין", "שקר"]

abbrev challenges1334 (withinScope accepted : Bool) := withinScope = true ∧ accepted = true

theorem textualCase  :
    ((words.drop 0).take 5 = ["איבעית", "אימא", "(יחזקאל", "כג,", "כ)"]) ∧
    (¬ challenges1334 false true ∧ challenges1334 true true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 9).take 9 = ["ואיבעית", "אימא", "(תהלים", "קמד,", "ח)", "אשר", "פיהם", "דבר", "שוא"]) ∧
    (¬ challenges1334 s false ∧ (challenges1334 s true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoRepliesToYustenisAccount
