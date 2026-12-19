import VerifiedTalmud.Catalog
/-! 18b:10. He killed them. Officials from Rome killed him. -/
namespace Talmud.TrajanSlain
open Catalog

def words : List String := ["אעפ\"כ", "הרגן", "מיד", "אמרו", "לא", "זזו", "משם", "עד", "שבאו", "דיופלי", "מרומי", "ופצעו", "את", "מוחו", "בגיזרין:"]

abbrev killed3624 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אעפ\"כ", "הרגן"]) ∧
    (killed3624 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 8 = ["עד", "שבאו", "דיופלי", "מרומי", "ופצעו", "את", "מוחו", "בגיזרין:"]) ∧
    (killed3624 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TrajanSlain
