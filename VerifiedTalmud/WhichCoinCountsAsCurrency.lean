import VerifiedTalmud.Catalog
/-! 44a:8, 44a:9. Rabbi Shimon reminds his father Rabbi Yehuda HaNasi of the earlier version. High value makes gold the currency there. Circulation favors silver in the later version. Taking the commodity binds the currency side. Use the mishna’s later version and restrict the relation to the three listed pairs of coins. All three are directional, so no permitted move has a permitted converse. -/
namespace Talmud.WhichCoinCountsAsCurrency
open Catalog

def paragraph8 : List String := ["מתני׳", "הזהב", "קונה", "את", "הכסף", "הכסף", "אינו", "קונה", "את", "הזהב"]
def paragraph9 : List String := ["הנחשת", "קונה", "את", "הכסף", "והכסף", "אינו", "קונה", "את", "הנחשת", "מעות", "הרעות", "קונות", "את", "היפות", "והיפות", "אינן", "קונות", "את", "הרעות"]
def context44ap14 : List String := ["גמ׳", "מתני", "ליה", "רבי", "לרבי", "שמעון", "בריה", "הזהב", "קונה", "את", "הכסף", "א\"ל", "רבי", "שנית", "לנו", "בילדותיך", "הכסף", "קונה", "את", "הזהב", "ותחזור", "ותשנה", "לנו", "בזקנותיך", "הזהב", "קונה", "את", "הכסף"]
def context44ap15 : List String := ["בילדותיה", "מאי", "סבר", "ובזקנותיה", "מאי", "סבר", "בילדותיה", "סבר", "דהבא", "דחשיב", "הוי", "טבעא", "כספא", "דלא", "חשיב", "הוי", "פירא", "וקני", "ליה", "פירא", "לטבעא", "בזקנותיה", "סבר", "כספא"]
def context44bp1 : List String := ["דחריף", "הוי", "טבעא", "דהבא", "דלא", "חריף", "הוי", "פירא", "וקני", "ליה", "פירא", "לטבעא"]
def words : List String := paragraph8 ++ paragraph9

inductive Coin where
  | gold | silver | copper | poor | good
  deriving DecidableEq
def acquires (early : Bool) : Coin → Coin → Bool
  | .gold, .silver => !early
  | .silver, .gold => early
  | .copper, .silver => true
  | .poor, .good => true
  | _, _ => false

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context44ap14.drop 1).take 3 = ["מתני", "ליה", "רבי"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((context44ap14.drop 4).take 3 = ["לרבי", "שמעון", "בריה"]) else
  false

theorem gold (early : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (context44ap15.drop 8).take 4 = ["דהבא", "דחשיב", "הוי", "טבעא"] ∧
     (context44bp1.drop 0).take 3 = ["דחריף", "הוי", "טבעא"] ∧
     (words.drop 1).take 9 = ["הזהב", "קונה", "את", "הכסף", "הכסף", "אינו", "קונה", "את", "הזהב"]) ∧
    (acquires early .gold .silver = acquires (!early) .silver .gold ∧ acquires early .silver .gold ≠ acquires early .gold .silver) := by
  refine ⟨by decide, ?_⟩
  cases early <;> decide

theorem otherPairs (a b : Coin) :
    ((words.drop 10).take 4 = ["הנחשת", "קונה", "את", "הכסף"] ∧
     (words.drop 19).take 10 = ["מעות", "הרעות", "קונות", "את", "היפות", "והיפות", "אינן", "קונות", "את", "הרעות"]) ∧
    (acquires false .copper .silver = true ∧ acquires false .poor .good = true ∧ (acquires false a b = true → acquires false b a = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WhichCoinCountsAsCurrency
