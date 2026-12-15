import VerifiedTalmud.Catalog
/-! 12a:4–5. The first flag says it is afternoon, the second that the daily afternoon offering was already slaughtered. In the morning it is its time; in the afternoon it must come after the daily offering. The first flag says the additional prayer was delayed, the second that the time of the afternoon prayer has come. Result 1 means the afternoon prayer is said first, 2 the additional prayer. Plain רבי יוחנן is taken as rabbi-yochanan-b-napacha. -/
namespace Talmud.MinchaBeforeMusafAfterNoon
open Catalog

def paragraph4 : List String := ["ומי", "איכא", "מידי", "דאילו", "שחיט", "ליה", "מצפרא", "אמרת", "זימניה", "הוא", "וכי", "מטי", "בין", "הערבים", "אמרת", "יאוחר", "דבר"]
def paragraph5 : List String := ["אין", "דהא\"ר", "יוחנן", "הלכה", "מתפלל", "של", "מנחה", "ואח\"כ", "מתפלל", "של", "מוספין"]

def words : List String := paragraph4 ++ paragraph5
abbrev slaughterOk (afternoon tamidDone : Bool) : Bool := !afternoon || tamidDone
abbrev firstPrayer (late minchaTime : Bool) : Nat := if late && minchaTime then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 1 = ["יוחנן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 7 = ["דאילו", "שחיט", "ליה", "מצפרא", "אמרת", "זימניה", "הוא"]) ∧
    (slaughterOk false t = true ∧ slaughterOk true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (l m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 3 = ["מתפלל", "של", "מנחה"]) ∧
    (firstPrayer l m = 1 ↔ l = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases m <;> decide

end Talmud.MinchaBeforeMusafAfterNoon
