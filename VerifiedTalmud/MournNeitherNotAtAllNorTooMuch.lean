import VerifiedTalmud.Catalog
/-! 60b:11–13. The flag marks a food once used in the Temple service. By their logic, bread (meal offerings), fruit (first fruits) and water (water libation) would also be forbidden. Rabbi Yehoshua is taken as Rabbi Yehoshua ben Ḥananya. Level 0 is no mourning, 1 a measured mourning, 2 excessive mourning. Not mourning is impossible after the decree, and excessive mourning is impossible because the community cannot bear it. -/
namespace Talmud.MournNeitherNotAtAllNorTooMuch
open Catalog

def paragraph11 : List String := ["תנו", "רבנן", "כשחרב", "הבית", "בשניה", "רבו", "פרושין", "בישראל", "שלא", "לאכול", "בשר", "ושלא", "לשתות", "יין", "נטפל", "להן", "ר'", "יהושע", "אמר", "להן", "בני", "מפני", "מה", "אי", "אתם", "אוכלין", "בשר", "ואין", "אתם", "שותין", "יין", "אמרו", "לו", "נאכל", "בשר", "שממנו", "מקריבין", "על", "גבי", "מזבח", "ועכשיו", "בטל", "נשתה", "יין", "שמנסכין", "על", "גבי", "המזבח", "ועכשיו", "בטל"]
def paragraph12 : List String := ["אמר", "להם", "א\"כ", "לחם", "לא", "נאכל", "שכבר", "בטלו", "מנחות", "אפשר", "בפירות", "פירות", "לא", "נאכל", "שכבר", "בטלו", "בכורים", "אפשר", "בפירות", "אחרים", "מים", "לא", "נשתה", "שכבר", "בטל", "ניסוך", "המים", "שתקו"]
def paragraph13 : List String := ["אמר", "להן", "בני", "בואו", "ואומר", "לכם", "שלא", "להתאבל", "כל", "עיקר", "אי", "אפשר", "שכבר", "נגזרה", "גזרה", "ולהתאבל", "יותר", "מדאי", "אי", "אפשר", "שאין", "גוזרין", "גזירה", "על", "הצבור", "אא\"כ", "רוב", "צבור", "יכולין", "לעמוד", "בה", "דכתיב", "(מלאכי", "ג,", "ט)", "במארה", "אתם", "נארים", "ואותי", "אתם", "קובעים", "הגוי", "כולו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev forbiddenByTheirLogic (usedInTemple : Bool) : Bool := usedInTemple
abbrev permittedMourning (level : Nat) : Bool := level == 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 17).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 53).take 6 = ["לחם", "לא", "נאכל", "שכבר", "בטלו", "מנחות"]) ∧
    (forbiddenByTheirLogic true = true ∧ forbiddenByTheirLogic false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 84).take 6 = ["שלא", "להתאבל", "כל", "עיקר", "אי", "אפשר"]) ∧
    (permittedMourning 1 = true ∧ permittedMourning 0 = false ∧ permittedMourning 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MournNeitherNotAtAllNorTooMuch
