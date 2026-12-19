import VerifiedTalmud.Catalog
/-! 36a:13–14. Number Rabbi Meir’s answers in order. Stage zero models Rabbi Yehuda’s conduct condition. The first three texts counter successive proposed exclusions, down to idolatry. For the extreme case distinguish the bare designation from a favorable one. The final citation supplies the latter even after the description as no people of Mine. -/
namespace Talmud.FoolishUnfaithfulAndCorruptChildren
open Catalog

def paragraph13 : List String := ["מאי", "ואומר", "וכי", "תימא", "סכלי", "הוא", "דמקרי", "בני", "כי", "לית", "בהו", "הימנותייהו", "לא", "מיקרו", "בני", "ת\"ש", "ואומר", "בנים", "לא", "אמון", "בם"]
def paragraph14 : List String := ["וכי", "תימא", "כי", "לית", "בהו", "הימנותא", "הוא", "דמיקרו", "בנים", "כי", "פלחו", "לעבודת", "כוכבים", "לא", "מיקרו", "בנים", "ת\"ש", "ואומר", "זרע", "מרעים", "בנים", "משחיתים", "וכ\"ת", "בנים", "משחיתים", "הוא", "דמיקרו", "בני", "מעלייא", "לא", "מיקרו", "ת\"ש", "ואומר", "והיה", "במקום", "אשר", "יאמר", "להם", "לא", "עמי", "אתם", "יאמר", "להם", "בני", "אל", "חי"]

def words : List String := paragraph13 ++ paragraph14
def context36ap12 : List String := ["רבי", "מאיר", "אומר", "בין", "כך", "ובין", "כך", "אתם", "קרוים", "בנים", "שנאמר", "(ירמיהו", "ד,", "כב)", "בנים", "סכלים", "המה", "ואומר", "(דברים", "לב,", "כ)", "בנים", "לא", "אמון", "בם", "ואומר", "(ישעיהו", "א,", "ד)", "זרע", "מרעים", "בנים", "משחיתים", "ואומר", "(הושע", "ב,", "א)", "והיה", "במקום", "אשר", "יאמר", "להם", "לא", "עמי", "אתם", "יאמר", "להם", "בני", "אל", "חי"]
def context36ap11 : List String := ["ובין", "לאביי", "ובין", "לרבא", "האי", "בנים", "אתם", "מאי", "דרשי", "ביה", "האי", "מיבעי", "לכדתניא", "בנים", "אתם", "לה'", "אלהיכם", "בזמן", "שאתם", "נוהגים", "מנהג", "בנים", "אתם", "קרוים", "בנים", "אין", "אתם", "נוהגים", "מנהג", "בנים", "אין", "אתם", "קרוים", "בנים", "דברי", "ר'", "יהודה"]
inductive Case where
  | obedient | foolish | faithless | corrupt
  deriving DecidableEq
def rank : Case → Nat
  | .obedient => 0
  | .foolish => 1
  | .faithless => 2
  | .corrupt => 3
def addressed (evidence : Nat) (c : Case) := decide (rank c ≤ evidence)
def unqualified (evidence : Nat) (c : Case) := c == .obedient || (addressed evidence c && decide (4 ≤ evidence))
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context36ap12.drop 0).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context36ap11.drop 34).take 3 = ["דברי", "ר'", "יהודה"]) else
  false

theorem textualCase (c : Case) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 4 = ["סכלי", "הוא", "דמקרי", "בני"] ∧
     (words.drop 17).take 4 = ["בנים", "לא", "אמון", "בם"] ∧
     (words.drop 30).take 7 = ["כי", "פלחו", "לעבודת", "כוכבים", "לא", "מיקרו", "בנים"] ∧
     (words.drop 39).take 4 = ["זרע", "מרעים", "בנים", "משחיתים"]) ∧
    (((context36ap11.drop 25).take 9 = ["אין", "אתם", "נוהגים", "מנהג", "בנים", "אין", "אתם", "קרוים", "בנים"] ∧ (context36ap12.drop 3).take 7 = ["בין", "כך", "ובין", "כך", "אתם", "קרוים", "בנים"]) ∧ ((addressed 0 c ≠ addressed 3 c ↔ c ≠ .obedient) ∧ (addressed 1 c ≠ addressed 2 c ↔ c = .faithless) ∧ (addressed 2 c ≠ addressed 3 c ↔ c = .corrupt))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 44).take 8 = ["בנים", "משחיתים", "הוא", "דמיקרו", "בני", "מעלייא", "לא", "מיקרו"] ∧
     (words.drop 62).take 5 = ["יאמר", "להם", "בני", "אל", "חי"]) ∧
    ((addressed n .corrupt = true ∧ unqualified n .corrupt = false) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨ha, hu⟩
    change decide (3 ≤ n) = true at ha
    change (false || (decide (3 ≤ n) && decide (4 ≤ n))) = false at hu
    simp [ha] at hu
    have hn := of_decide_eq_true ha
    omega
  · rintro rfl
    decide

end Talmud.FoolishUnfaithfulAndCorruptChildren
