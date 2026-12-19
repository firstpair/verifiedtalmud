import VerifiedTalmud.Catalog
/-! 50a:1–2. Seven in any case. It says enough for Shabbat. -/
namespace Talmud.MerelyAMnemonic
open Catalog

def paragraph1 : List String := ["מ\"מ", "שבעה", "הוו", "אלא", "תנא", "בעלמא", "קאי", "ומאי", "כדי", "לשבת", "וב'", "ימים", "טובים", "של", "ר\"ה", "סימנא", "בעלמא"]
def paragraph2 : List String := ["דיקא", "נמי", "דקתני", "כדי", "לשבת", "ולא", "קתני", "לשבת", "ולב'", "ימים", "טובים", "של", "ר\"ה", "ש\"מ:"]

def words : List String := paragraph1 ++ paragraph2
abbrev lambs3483 : Nat := 7

theorem textualCase  :
    ((words.drop 0).take 3 = ["מ\"מ", "שבעה", "הוו"]) ∧
    (lambs3483 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 5 = ["דיקא", "נמי", "דקתני", "כדי", "לשבת"]) ∧
    (lambs3483 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MerelyAMnemonic
