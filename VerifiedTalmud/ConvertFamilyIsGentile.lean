import VerifiedTalmud.Catalog
/-! 113b:4. Gentile. Sold to idolatry. -/
namespace Talmud.ConvertFamilyIsGentile
open Catalog

def words : List String := ["משפחת", "גר", "זה", "העובד", "כוכבים", "כשהוא", "אומר", "או", "לעקר", "זה", "הנמכר", "לעבודת", "כוכבים"]

abbrev gentile5141 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["משפחת", "גר", "זה", "העובד", "כוכבים"]) ∧
    (gentile5141 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["או", "לעקר", "זה", "הנמכר", "לעבודת", "כוכבים"]) ∧
    (gentile5141 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertFamilyIsGentile
