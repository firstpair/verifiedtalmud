import VerifiedTalmud.Catalog
/-! 120a:8–10. Up to three days; the input is the number of days. Rabbi Yehuda ben Bava adds that not every person, place or hour is alike. Both the forehead and the countenance with the nose; Abaye (or Rav Kahana) cites “the show of their countenance witnesses against them”. Rav Kahana is not named. -/
namespace Talmud.ThreeDaysAndTheCountenance
open Catalog

def paragraph8 : List String := ["מתני׳", "אין", "מעידין", "אלא", "על", "פרצוף", "פנים", "עם", "החוטם", "אע\"פ", "שיש", "סימנין", "בגופו", "ובכליו", "אין", "מעידין", "אלא", "עד", "שתצא", "נפשו", "ואפי'", "ראוהו", "מגוייד", "וצלוב", "והחיה", "אוכלת", "בו", "אין", "מעידין", "אלא", "עד", "ג'", "ימים"]
def paragraph9 : List String := ["ר'", "יהודה", "בן", "בבא", "אומר", "לא", "כל", "האדם", "ולא", "כל", "המקום", "ולא", "כל", "השעות", "שוין:"]
def paragraph10 : List String := ["גמ׳", "תנו", "רבנן", "פדחת", "ולא", "פרצוף", "פנים", "פרצוף", "פנים", "ולא", "פדחת", "אין", "מעידין", "עד", "שיהו", "שניהם", "עם", "החוטם", "אמר", "אביי", "ואיתימא", "רב", "כהנא", "מאי", "קרא", "(ישעיהו", "ג,", "ט)", "הכרת", "פניהם", "ענתה", "בם"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev mayTestify (days : Nat) : Bool := days ≤ 3
abbrev identified (forehead countenance : Bool) := forehead && countenance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-bava» then decide ((words.drop 34).take 4 = ["יהודה", "בן", "בבא", "אומר"]) else
  if p = «abaye» then decide ((words.drop 66).take 3 = ["אמר", "אביי", "ואיתימא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yehudah-b-bava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 7 = ["והחיה", "אוכלת", "בו", "אין", "מעידין", "אלא", "עד"]) ∧
    (mayTestify d = true ↔ d ≤ 3) := by
  refine ⟨by decide, ?_⟩
  simp [mayTestify]

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-bava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 59).take 7 = ["אין", "מעידין", "עד", "שיהו", "שניהם", "עם", "החוטם"]) ∧
    (identified true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ThreeDaysAndTheCountenance
