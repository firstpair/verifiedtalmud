import VerifiedTalmud.Catalog
/-! 64a:10. Count each named act once. A true flag marks Peor. -/
namespace Talmud.PeorVowWithdrawn
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "מעשה", "בנכרית", "אחת", "שהיתה", "חולה", "ביותר", "אמרה", "תעמוד", "ההיא", "אשה", "מחוליה", "תלך", "ותעבוד", "לכל", "ע\"ז", "שבעולם", "עמדה", "(ועבדה)", "לכל", "ע\"ז", "שבעולם", "כיון", "שהגיע", "לפעור", "שאלה", "לכומרים", "במה", "עובדין", "לזו", "אמרו", "לה", "אוכלין", "תרדין", "ושותין", "שכר", "ומתריזין", "בפניה", "אמרה", "מוטב", "שתחזור", "ההוא", "אשה", "לחוליה", "ולא", "תעבוד", "ע\"ז", "בכך"]

abbrev fulfils (peor : Bool) := !peor

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 2).take 3 = ["יהודה", "אמר", "רב"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 36).take 6 = ["אוכלין", "תרדין", "ושותין", "שכר", "ומתריזין", "בפניה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 43).take 5 = ["מוטב", "שתחזור", "ההוא", "אשה", "לחוליה"]) ∧
    (fulfils p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PeorVowWithdrawn
