import VerifiedTalmud.Catalog
/-! 100b:3. The day on which news arrives has different comparators. -/
namespace Talmud.ReportAndBurial
open Catalog

def words : List String := ["מאי", "דרבה", "בר", "רב", "הונא", "דתניא", "יום", "שמועה", "כיום", "קבורה", "למצות", "שבעה", "ושלשים", "ולאכילת", "פסחים", "כיום", "ליקוט", "עצמות", "אחד", "זה", "ואחד", "זה", "טובל", "ואוכל", "בקדשים", "לערב"]

def analogy (p : Person) (meal : Bool) :=
  if p = «rabbah-b-rav-huna» then if meal then (words.drop 16).take 2 else (words.drop 9).take 1 else []
theorem readings : analogy «rabbah-b-rav-huna» false = ["קבורה"] ∧ analogy «rabbah-b-rav-huna» true = ["ליקוט","עצמות"] ∧
    (words.drop 11).take 2 = ["שבעה","ושלשים"] := by decide
theorem noSingle (v : List String) : ¬ ∀ meal, analogy «rabbah-b-rav-huna» meal = v := by
  intro h
  exact (by decide : analogy «rabbah-b-rav-huna» true ≠ analogy «rabbah-b-rav-huna» false) ((h true).trans (h false).symm)

end Talmud.ReportAndBurial
