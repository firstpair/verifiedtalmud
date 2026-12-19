import VerifiedTalmud.Catalog
/-! 149b:9. Punishing the righteous. Evil. -/
namespace Talmud.PunishingRighteousNotGood
open Catalog

def words : List String := ["אלא", "מהכא", "(משלי", "יז,", "כו)", "גם", "ענוש", "לצדיק", "לא", "טוב", "אין", "לא", "טוב", "אלא", "רע", "וכתיב", "(תהלים", "ה,", "ה)", "כי", "לא", "אל", "חפץ", "רשע", "אתה", "לא", "יגורך", "רע", "צדיק", "אתה", "ה'", "ולא", "יגור", "במגורך", "רע"]

abbrev good4677 : Bool := false

theorem textualCase  :
    ((words.drop 5).take 5 = ["גם", "ענוש", "לצדיק", "לא", "טוב"]) ∧
    (good4677 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["אין", "לא", "טוב", "אלא", "רע"]) ∧
    (good4677 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PunishingRighteousNotGood
