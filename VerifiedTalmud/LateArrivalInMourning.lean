import VerifiedTalmud.Catalog
/-! 50a:9. Taking the first three days as the earlier limit, the nearby mourner gains precisely days four through seven under Rabbi Shimon’s extension, with other conditions fixed. Among nearby arrivals sharing the household count, a one-day delay exhausts Rabbi Shimon’s window exactly when arrival was on day seven. -/
namespace Talmud.LateArrivalInMourning
open Catalog

def words : List String := ["ממקום", "רחוק", "מונה", "לעצמו", "מכאן", "ואילך", "אפילו", "בא", "ממקום", "קרוב", "מונה", "לעצמו", "רבי", "שמעון", "אומר", "אפילו", "ביום", "השביעי", "בא", "ממקום", "קרוב", "מונה", "עמהן"]

def joins (limit day : Nat) := 1 ≤ day ∧ day ≤ limit

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 12).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 8 = ["מכאן", "ואילך", "אפילו", "בא", "ממקום", "קרוב", "מונה", "לעצמו"] ∧
     (words.drop 12).take 11 = ["רבי", "שמעון", "אומר", "אפילו", "ביום", "השביעי", "בא", "ממקום", "קרוב", "מונה", "עמהן"]) ∧
    ((joins 7 d ∧ ¬ joins 3 d) ↔ 4 ≤ d ∧ d ≤ 7) := by
  refine ⟨by decide, ?_⟩
  unfold joins
  omega

theorem consequence (d : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 8 = ["אפילו", "ביום", "השביעי", "בא", "ממקום", "קרוב", "מונה", "עמהן"]) ∧
    (joins 7 d → (¬joins 7 (d+1) ↔ d = 7)) := by
  refine ⟨by decide, ?_⟩
  unfold joins
  omega

end Talmud.LateArrivalInMourning
