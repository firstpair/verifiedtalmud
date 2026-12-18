import VerifiedTalmud.Catalog
/-! 32a:1–8. Count the days he drank wine during his naziriteship. Up to thirty days both penalties match; a long naziriteship separates them. -/
namespace Talmud.PenaltyForTheBrokenVow
open Catalog

def paragraph1 : List String := ["ואת", "אחד", "עשר:"]
def paragraph2 : List String := ["גמ׳", "מני", "מתני'", "לא", "ר'", "יוסי", "ולא", "רבנן"]
def paragraph3 : List String := ["דתניא", "מי", "שנדר", "ועבר", "על", "נזירותו", "אין", "נזקקין", "לו", "אלא", "א\"כ", "מונה", "בהן", "איסור", "כימים", "שנהג", "בהם", "היתר", "ר'", "יוסי", "אומר", "דיו", "שלשים", "יום"]
def paragraph4 : List String := ["אי", "רבנן", "קשיא", "נזירות", "מועטת", "אי", "ר'", "יוסי", "קשיא", "נזירות", "מרובה"]
def paragraph5 : List String := ["איבעית", "תימא", "ר'", "יוסי", "ואיבעית", "תימא", "רבנן", "איבעית", "תימא", "ר'", "יוסי", "כאן", "בנזירות", "מרובה", "כאן", "בנזירות", "מועטת"]
def paragraph6 : List String := ["ואיבעית", "תימא", "רבנן", "לא", "תימא", "משעה", "שנזר", "אלא", "אימא", "כמשעה", "שנזר:"]
def paragraph7 : List String := ["נשאל", "לחכמים", "והתירוהו", "וכו':", "א\"ר", "ירמיה", "מדב\"ש", "נשמע", "לדבית", "הלל", "לאו", "אמרי", "ב\"ש", "הקדש", "בטעות", "הוי", "הקדש", "כיון", "דאיגלאי", "מילתא", "דלאו", "שפיר", "נזר", "תצא", "ותרעה", "בעדר"]
def paragraph8 : List String := ["לב\"ה", "נמי", "אע\"ג", "דאמרי", "תמורה", "בטעות", "הויא", "תמורה", "ה\"מ", "היכא", "דאיתיה", "לעיקר", "הקדש", "אבל", "היכא", "דמיתעקר", "עיקר", "הקדש", "איתעקר", "נמי", "תמורה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev yose2226 (used : Nat) : Nat := min used 30
abbrev rabbis2226 (used : Nat) : Nat := used

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 29).take 3 = ["ר'", "יוסי", "אומר"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 78).take 2 = ["א\"ר", "ירמיה"]) else
  false

theorem textualCase (u : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 29).take 6 = ["ר'", "יוסי", "אומר", "דיו", "שלשים", "יום"]) ∧
    (yose2226 u ≤ 30) := by
  refine ⟨by decide, ?_⟩
  unfold yose2226
  omega

theorem consequence (u : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 35).take 11 = ["אי", "רבנן", "קשיא", "נזירות", "מועטת", "אי", "ר'", "יוסי", "קשיא", "נזירות", "מרובה"]) ∧
    (yose2226 u = rabbis2226 u ↔ u ≤ 30) := by
  refine ⟨by decide, ?_⟩
  unfold yose2226 rabbis2226
  omega

end Talmud.PenaltyForTheBrokenVow
