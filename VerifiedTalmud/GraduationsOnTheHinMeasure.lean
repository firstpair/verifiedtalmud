import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 87b:19–21. Measure in quarters of a log and use the aligned conversion of twelve log per hin. Follow the order in Rabbi Eliezer bar Rabbi Tzadok’s statement. Verify exact halves, thirds and quarters without rounding. -/
namespace Talmud.GraduationsOnTheHinMeasure
open Catalog

def paragraph19 : List String := ["מתני׳", "שבע", "מדות", "של", "לח", "היו", "במקדש", "הין", "וחצי", "הין", "ושלישית", "ההין", "ורביעית", "ההין"]
def paragraph20 : List String := ["לוג", "וחצי", "לוג", "ורביעית", "לוג"]
def paragraph21 : List String := ["ר'", "אליעזר", "בר", "ר'", "צדוק", "אומר", "שנתות", "היו", "בהין", "עד", "כאן", "לפר", "ועד", "כאן", "לאיל", "עד", "כאן", "לכבש"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev hin : Nat := 12 * 4
abbrev marks := [hin / 2, hin / 3, hin / 4]
abbrev sizes := hin :: (marks ++ [4,2,1])

def inPassage (p : Person) : Bool :=
  if p = «eliezer-bar-tzadok-menachot» then decide ((words.drop 20).take 4 = ["אליעזר", "בר", "ר'", "צדוק"]) else
  false

theorem textualCase  :
    (inPassage «eliezer-bar-tzadok-menachot» = true ∧
     (words.drop 1).take 6 = ["שבע", "מדות", "של", "לח", "היו", "במקדש"] ∧
     (words.drop 7).take 7 = ["הין", "וחצי", "הין", "ושלישית", "ההין", "ורביעית", "ההין"] ∧
     (words.drop 14).take 5 = ["לוג", "וחצי", "לוג", "ורביעית", "לוג"]) ∧
    (sizes.length = 7 ∧ sizes.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «eliezer-bar-tzadok-menachot» = true ∧
     (words.drop 23).take 14 = ["צדוק", "אומר", "שנתות", "היו", "בהין", "עד", "כאן", "לפר", "ועד", "כאן", "לאיל", "עד", "כאן", "לכבש"]) ∧
    (marks = [24,16,12] ∧ 2 * marks[0]! = hin ∧ 3 * marks[1]! = hin ∧ 4 * marks[2]! = hin) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GraduationsOnTheHinMeasure
