import VerifiedTalmud.Catalog
/-! 36b:15–16. The first flag marks a man’s mother, the second a woman forbidden to him. “If your brother, the son of your mother, entice you” implies a son may be alone with his mother. Rabbi Yoḥanan is cited by abbreviation and not linked. With any woman forbidden to him by the Torah’s incest laws. -/
namespace Talmud.SecludedOnlyWithHisMother
open Catalog

def paragraph15 : List String := ["ייחוד", "דבת", "ישראל", "דאורייתא", "היא", "דאמר", "ר'", "יוחנן", "משום", "ר\"ש", "בן", "יהוצדק", "רמז", "לייחוד", "מן", "התורה", "מנין", "שנאמר", "(דברים", "יג,", "ז)", "כי", "יסיתך", "אחיך", "בן", "אמך", "וכי", "בן", "אם", "מסית", "בן", "אב", "אינו", "מסית"]
def paragraph16 : List String := ["אלא", "בן", "מתייחד", "עם", "אמו", "ואין", "אחר", "מתייחד", "עם", "כל", "עריות", "שבתורה"]

def words : List String := paragraph15 ++ paragraph16
abbrev maySeclude (isMother forbiddenRelation : Bool) := isMother || !forbiddenRelation

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 10).take 2 = ["בן", "יהוצדק"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 12).take 5 = ["רמז", "לייחוד", "מן", "התורה", "מנין"]) ∧
    (maySeclude true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 39).take 7 = ["ואין", "אחר", "מתייחד", "עם", "כל", "עריות", "שבתורה"]) ∧
    (maySeclude false true = false ∧ maySeclude m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SecludedOnlyWithHisMother
