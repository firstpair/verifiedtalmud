import VerifiedTalmud.Catalog
/-! 32b:10–11. The first flag marks praise, the second shame. Praise is said quietly, as in the confession of tithes; shame loudly, as in the first-fruits declaration. So that sinners are not shamed: the verse puts the sin offering in the same place as the burnt offering. -/
namespace Talmud.PraiseQuietlyAndPrayerInWhisper
open Catalog

def paragraph10 : List String := ["שבחו", "בקול", "נמוך", "מן", "וידוי", "המעשר", "גנותו", "בקול", "רם", "ממקרא", "ביכורים"]
def paragraph11 : List String := ["וגנותו", "בקול", "רם", "והאמר", "רבי", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי", "מפני", "מה", "תקנו", "תפלה", "בלחש", "כדי", "שלא", "לבייש", "את", "עוברי", "עבירה", "שהרי", "לא", "חלק", "הכתוב", "מקום", "בין", "חטאת", "לעולה"]

def words : List String := paragraph10 ++ paragraph11
abbrev loudVoice (praise shame : Bool) : Bool := shame && !praise

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 3 = ["והאמר", "רבי", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 17).take 5 = ["משום", "רבי", "שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["שבחו", "בקול", "נמוך", "מן", "וידוי", "המעשר"]) ∧
    (loudVoice true s = false ∧ loudVoice false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 27).take 6 = ["כדי", "שלא", "לבייש", "את", "עוברי", "עבירה"]) ∧
    (loudVoice p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PraiseQuietlyAndPrayerInWhisper
