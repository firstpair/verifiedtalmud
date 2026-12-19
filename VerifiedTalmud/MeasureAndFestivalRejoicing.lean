import VerifiedTalmud.Catalog
/-! 8a:8–10. The passage appeals to a secular levy to interpret the measure of ordinary funds. Check the actual shared two-letter sequence while distinguishing the forms. The inference to the source of funds is exegetical. The continuation on 8b:1 excludes categories that cannot supply a festival offering. In this list the priest’s additional portions enlarge the options but still leave out birds and meal offerings. Assume the diner has a share. -/
namespace Talmud.MeasureAndFestivalRejoicing
open Catalog

def paragraph8 : List String := ["מאי", "משמע", "דהאי", "מסת", "לישנא", "דחולין", "הוא", "דכתיב", "(אסתר", "י,", "א)", "וישם", "המלך", "אחשורוש", "מס", "על", "הארץ:"]
def paragraph9 : List String := ["ישראל", "יוצאין", "ידי", "חובתן", "בנדרים", "ונדבות:", "ת\"ר", "(דברים", "טז,", "יד)", "ושמחת", "בחגך", "לרבות", "כל", "מיני", "שמחות", "לשמחה", "מכאן", "אמרו", "חכמים", "ישראל", "יוצאין", "ידי", "חובתן", "בנדרים", "ונדבות", "ובמעשר", "בהמה"]
def paragraph10 : List String := ["והכהנים", "בחטאת", "ואשם", "ובבכור", "ובחזה", "ושוק", "יכול", "אף", "בעופות", "ובמנחות", "ת\"ל", "ושמחת", "בחגך"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
def context8bp1 : List String := ["מי", "שחגיגה", "באה", "מהם", "יצאו", "אלו", "שאין", "חגיגה", "באה", "מהם"]
inductive Portion where
  | pledge | gift | tithe | sin | guilt | firstborn | breast | leg | bird | meal
  deriving DecidableEq
def rejoices (priest : Bool) : Portion → Bool
  | .pledge | .gift | .tithe => true
  | .bird | .meal => false
  | _ => priest
def taxStem (s : String) := s.toList.take 2

def inPassage (p : Person) : Bool :=
  if p = «ahasuerus» then decide ((words.drop 12).take 2 = ["המלך", "אחשורוש"]) else
  false

theorem textualCase  :
    (inPassage «ahasuerus» = true ∧
     (words.drop 3).take 4 = ["מסת", "לישנא", "דחולין", "הוא"] ∧
     (words.drop 11).take 6 = ["וישם", "המלך", "אחשורוש", "מס", "על", "הארץ:"]) ∧
    (taxStem "מסת" = taxStem "מס" ∧ "מסת" ≠ "מס") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Portion) :
    ((words.drop 27).take 7 = ["ושמחת", "בחגך", "לרבות", "כל", "מיני", "שמחות", "לשמחה"] ∧
     (words.drop 41).take 4 = ["בנדרים", "ונדבות", "ובמעשר", "בהמה"] ∧
     (words.drop 45).take 6 = ["והכהנים", "בחטאת", "ואשם", "ובבכור", "ובחזה", "ושוק"] ∧
     (words.drop 51).take 4 = ["יכול", "אף", "בעופות", "ובמנחות"]) ∧
    (((context8bp1.drop 0).take 10 = ["מי", "שחגיגה", "באה", "מהם", "יצאו", "אלו", "שאין", "חגיגה", "באה", "מהם"]) ∧ ((rejoices false p = true → rejoices true p = true) ∧ (rejoices true p = false ↔ p = .bird ∨ p = .meal))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MeasureAndFestivalRejoicing
