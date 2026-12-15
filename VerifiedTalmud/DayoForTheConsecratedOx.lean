import VerifiedTalmud.Catalog
/-! 37b:14–16. The first flag marks reading “his neighbour” precisely, the second a consecrated victim. Read precisely, an ordinary ox that gored a consecrated one would be exempt. The tanna, Rabbi Shimon ben Menasya, is written in abbreviation and left unnamed. It suffices that what is derived be like its source: the source pays half damage for an innocuous ox, so here too only half. -/
namespace Talmud.DayoForTheConsecratedOx
open Catalog

def paragraph14 : List String := ["אמרי", "מאי", "קא", "סבר", "ר\"ש", "אי", "רעהו", "דוקא", "אפילו", "של", "הדיוט", "שנגח", "של", "הקדש", "ליפטר", "ואי", "רעהו", "לאו", "דוקא", "אפילו", "דהקדש", "נמי", "כי", "נגח", "דהדיוט", "ליחייב"]
def paragraph15 : List String := ["וכי", "תימא", "לעולם", "קסבר", "רעהו", "דוקא", "ומיהו", "דהדיוט", "כי", "נגח", "דהקדש", "היינו", "טעמא", "דמיחייב", "משום", "דקא", "מייתי", "ליה", "מקל", "וחומר", "דהדיוט", "ומה", "הדיוט", "שנגח", "של", "הדיוט", "חייב", "כי", "נגח", "דהקדש", "לא", "כל", "שכן", "דמיחייב"]
def paragraph16 : List String := ["דיו", "לבא", "מן", "הדין", "להיות", "כנדון", "מה", "להלן", "תם", "חצי", "נזק", "הכא", "נמי", "חצי", "נזק"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev liableToOther (onlyNeighbour victimConsecrated : Bool) : Bool := !(onlyNeighbour && victimConsecrated)
abbrev tamPays (tam : Bool) (damage : Nat) : Nat := if tam then damage / 2 else damage

theorem textualCase  :
    ((words.drop 5).take 3 = ["אי", "רעהו", "דוקא"]) ∧
    (liableToOther true true = false ∧ liableToOther false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 60).take 6 = ["דיו", "לבא", "מן", "הדין", "להיות", "כנדון"]) ∧
    (tamPays true 100 = 50 ∧ tamPays false 100 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DayoForTheConsecratedOx
