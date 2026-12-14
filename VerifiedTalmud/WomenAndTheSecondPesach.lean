import VerifiedTalmud.Catalog
/-! 91b:2–3. View 0 is Rabbi Yehuda, 1 Rabbi Yosei and 2 Rabbi Shimon. Status 2 means one slaughters for her alone, 1 that she joins others, 0 that she is excluded. “That man shall bear his sin” excludes a woman from a lamb of her own on the second Pesaḥ. -/
namespace Talmud.WomenAndTheSecondPesach
open Catalog

def paragraph2 : List String := ["גופא", "אשה", "בראשון", "שוחטין", "עליה", "בפני", "עצמה", "ובשני", "עושין", "אותה", "טפילה", "לאחרים", "דברי", "ר'", "יהודה", "ר'", "יוסי", "אומר", "אשה", "בשני", "שוחטין", "עליה", "בפני", "עצמה", "ואין", "צ\"ל", "בראשון", "ר\"ש", "אומר", "אשה", "בראשון", "עושין", "אותה", "טפילה", "לאחרים", "בשני", "אין", "שוחטין", "עליה", "כל", "עיקר"]
def paragraph3 : List String := ["במאי", "קמיפלגי", "רבי", "יהודה", "סבר", "(שמות", "יב,", "ד)", "במכסת", "נפשות", "ואפילו", "נשים", "וכי", "תימא", "א\"ה", "אפילו", "בשני", "נמי", "כתיב", "(במדבר", "ט,", "יג)", "חטאו", "ישא", "האיש", "ההוא", "איש", "אין", "אשה", "לא"]

def words : List String := paragraph2 ++ paragraph3
abbrev womanStatus (view : Nat) (secondPesach : Bool) : Nat := if view = 0 then (if secondPesach then 1 else 2) else if view = 1 then 2 else (if secondPesach then 0 else 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 1 = ["יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 16).take 1 = ["יוסי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 15).take 9 = ["ר'", "יוסי", "אומר", "אשה", "בשני", "שוחטין", "עליה", "בפני", "עצמה"]) ∧
    (womanStatus 1 s = 2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 67).take 4 = ["איש", "אין", "אשה", "לא"]) ∧
    (womanStatus 0 s = 2 ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WomenAndTheSecondPesach
