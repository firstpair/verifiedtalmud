import VerifiedTalmud.Catalog
/-! 120a:6. Fix the required amount of flesh and consider the hair in Rabbi Yohanan’s objection to Reish Lakish. Each relation is taken as sufficient. When the hair functions as a handle, contact is effective for either value of the protection predicate. -/
namespace Talmud.HandleOrProtectionForTheFlesh
open Catalog

def words : List String := ["איתיביה", "ר'", "יוחנן", "לריש", "לקיש", "עור", "שיש", "עליו", "כזית", "בשר", "הנוגע", "בציב", "היוצא", "ממנו", "ובשערה", "שכנגדו", "טמא", "מאי", "לאו", "משום", "שומר", "לא", "משום", "יד"]

abbrev contact (protects handle : Bool) := protects || handle

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 2 = ["לריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 10).take 7 = ["הנוגע", "בציב", "היוצא", "ממנו", "ובשערה", "שכנגדו", "טמא"]) ∧
    (contact true false = true ∧ contact false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 17).take 7 = ["מאי", "לאו", "משום", "שומר", "לא", "משום", "יד"]) ∧
    (contact p true = contact false true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HandleOrProtectionForTheFlesh
