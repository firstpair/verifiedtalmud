import VerifiedTalmud.Catalog
/-! 104b:10. The citation header occupies the first three tokens. The verse begins with the verb interpreted by the comparison. The example moves from the verse’s mighty men to a coin described as invalidated. The two forms are preserved separately. -/
namespace Talmud.TheDiscreditedCoinSimile
open Catalog

def words : List String := ["(איכה", "א,", "טו)", "סלה", "כל", "אבירי", "ה'", "בקרבי", "כאדם", "שאומר", "לחברו", "נפסלה", "מטבע", "זו"]

abbrev verse := (words.drop 3).take 5
abbrev comparison := words.drop 11

theorem textualCase  :
    ((words.drop 3).take 5 = ["סלה", "כל", "אבירי", "ה'", "בקרבי"]) ∧
    (verse.head? = some "סלה" ∧ verse.getLast? = some "בקרבי") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["כאדם", "שאומר", "לחברו", "נפסלה", "מטבע", "זו"]) ∧
    (comparison = ["נפסלה","מטבע","זו"] ∧ comparison.head? ≠ verse.head?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDiscreditedCoinSimile
