import VerifiedTalmud.Catalog
/-! 82a:11. Model the objection as requiring the attached produce to be reserved for her whenever the general security covers it. Apply Reish Lakish’s change of possessive to the attached produce in this clause. -/
namespace Talmud.ReishLakishEmendsTheAttachedProduceClause
open Catalog

def words : List String := ["וחכ\"א", "פירות", "המחוברים", "לקרקע", "שלו:", "אמאי", "והא", "כל", "נכסיו", "אחראין", "וערבאין", "לכתובתה", "אמר", "ריש", "לקיש", "תני", "שלה:"]

abbrev editor := «rabbi-shimon-b-lakish»
inductive Holder where | husband | wife deriving DecidableEq
abbrev reading (emended : Bool) := if emended then Holder.wife else .husband
abbrev compatible (secured : Bool) (h : Holder) := !secured || h == .wife

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 13).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 1).take 4 = ["פירות", "המחוברים", "לקרקע", "שלו:"] ∧
     (words.drop 6).take 6 = ["והא", "כל", "נכסיו", "אחראין", "וערבאין", "לכתובתה"]) ∧
    (compatible s (reading false) = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 5 = ["אמר", "ריש", "לקיש", "תני", "שלה:"]) ∧
    (editor = «rabbi-shimon-b-lakish» ∧ compatible true (reading e) = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ReishLakishEmendsTheAttachedProduceClause
