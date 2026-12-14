import VerifiedTalmud.Catalog
/-! 8a:4–5. No: one at a time, so that neither is emboldened by the other. Rabbi Yehuda derives it from “her” alone. The first tanna is Rabbi Shimon (written ר"ש, not named), who expounds the reason of the verse; the first flag marks the verse, the second his reading of its reason. -/
namespace Talmud.TwoSotasNotGivenTogether
open Catalog

def paragraph4 : List String := ["ת\"ר", "אין", "משקין", "שתי", "סוטות", "כאחת", "כדי", "שלא", "יהא", "לבה", "גס", "בחבירתה", "רבי", "יהודה", "אומר", "לא", "מן", "השם", "הוא", "זה", "אלא", "אמר", "קרא", "(במדבר", "ה,", "טז)", "אותה", "לבדה"]
def paragraph5 : List String := ["ות\"ק", "הכתיב", "אותה", "ת\"ק", "ר\"ש", "היא", "דדריש", "טעם", "דקרא", "ומה", "טעם", "קאמר", "מה", "טעם", "אותה", "לבדה", "כדי", "שלא", "יהא", "לבה", "גס", "בחבירתה"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayDrinkTogether (count : Nat) : Bool := count ≤ 1
abbrev firstTannaRule (verseOta readsReason : Bool) := verseOta && readsReason

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 4 = ["רבי", "יהודה", "אומר", "לא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 5 = ["אין", "משקין", "שתי", "סוטות", "כאחת"]) ∧
    (mayDrinkTogether 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 3 = ["דדריש", "טעם", "דקרא"]) ∧
    (firstTannaRule true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoSotasNotGivenTogether
