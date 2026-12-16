import VerifiedTalmud.Catalog
/-! 91a:17–18. Apply Rabbi Shimon’s landed property requirement to the amounts in the following baraita. Measure the land in whole dinars. Compare the land threshold to a hypothetical total-assets threshold. The difference occurs when movable assets alone carry the estate across the boundary. -/
namespace Talmud.TheExtraDinarBeyondFifteenHundred
open Catalog

def paragraph17 : List String := ["ר\"ש", "אומר", "אפי'", "יש", "שם", "נכסים", "שאין", "להם", "אחריות", "אינן", "כלום", "עד", "שיהיו", "שם", "נכסים", "שיש", "להן", "אחריות", "יותר", "על", "שתי", "הכתובות", "דינר:"]
def paragraph18 : List String := ["גמ׳", "ת\"ר", "לזו", "אלף", "ולזו", "חמש", "מאות", "אם", "יש", "שם", "מותר", "דינר", "אלו", "נוטלין", "כתובת", "אמן", "ואלו", "נוטלין", "כתובת", "אמן", "ואם", "לאו", "יחלקו", "בשוה:"]

def words : List String := paragraph17 ++ paragraph18
abbrev surplus112 (land : Nat) := 1000 + 500 + 1 ≤ land

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 12 = ["עד", "שיהיו", "שם", "נכסים", "שיש", "להן", "אחריות", "יותר", "על", "שתי", "הכתובות", "דינר:"] ∧
     (words.drop 25).take 5 = ["לזו", "אלף", "ולזו", "חמש", "מאות"]) ∧
    (surplus112 n ↔ 1500 < n) := by
  refine ⟨by decide, ?_⟩
  unfold surplus112
  omega

theorem consequence (l m : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 6 = ["נכסים", "שאין", "להם", "אחריות", "אינן", "כלום"] ∧
     (words.drop 30).take 5 = ["אם", "יש", "שם", "מותר", "דינר"] ∧
     (words.drop 43).take 4 = ["ואם", "לאו", "יחלקו", "בשוה:"]) ∧
    ((¬ surplus112 l ∧ surplus112 (l + m)) ↔ l ≤ 1500 ∧ 1500 < l + m) := by
  refine ⟨by decide, ?_⟩
  unfold surplus112
  omega

end Talmud.TheExtraDinarBeyondFifteenHundred
