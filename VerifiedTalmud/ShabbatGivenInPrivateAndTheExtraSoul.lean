import VerifiedTalmud.Catalog
/-! 16a:10–12. Rabbi Yoḥanan in the name of Rabbi Shimon ben Yoḥai: every mitzva was given publicly except Shabbat; the flag says the mitzva is Shabbat. Days of the week numbered 1–7 with Shabbat as 7; the additional soul is given on Shabbat eve and taken at its conclusion. -/
namespace Talmud.ShabbatGivenInPrivateAndTheExtraSoul
open Catalog

def paragraph10 : List String := ["א\"ר", "יוחנן", "משום", "ר'", "שמעון", "בן", "יוחי", "כל", "מצות", "שנתן", "להם", "הקב\"ה", "לישראל", "נתן", "להם", "בפרהסיא", "חוץ", "משבת", "שנתן", "להם", "בצנעא", "שנאמר", "(שמות", "לא,", "יז)", "ביני", "ובין", "בני", "ישראל", "אות", "היא", "לעולם"]
def paragraph11 : List String := ["אי", "הכי", "לא", "לענשו", "נכרים", "עלה", "שבת", "אודועי", "אודעינהו", "מתן", "שכרה", "לא", "אודעינהו", "ואי", "בעית", "אימא", "מתן", "שכרה", "נמי", "אודעינהו", "נשמה", "יתירה", "לא", "אודעינהו"]
def paragraph12 : List String := ["דאמר", "ר'", "שמעון", "בן", "לקיש", "נשמה", "יתירה", "נותן", "הקב\"ה", "באדם", "ערב", "שבת", "ולמוצאי", "שבת", "נוטלין", "אותה", "הימנו", "שנאמר", "(שמות", "לא,", "יז)", "שבת", "וינפש", "כיון", "ששבת", "ווי", "אבדה", "נפש:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev givenPublicly (isShabbat : Bool) : Bool := !isShabbat
abbrev extraSoul (p : Person) (day : Nat) : Bool := p = «rabbi-shimon-b-lakish» && day == 7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 4 = ["ר'", "שמעון", "בן", "יוחי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 57).take 4 = ["ר'", "שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 11 = ["כל", "מצות", "שנתן", "להם", "הקב\"ה", "לישראל", "נתן", "להם", "בפרהסיא", "חוץ", "משבת"]) ∧
    (givenPublicly a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 61).take 11 = ["נשמה", "יתירה", "נותן", "הקב\"ה", "באדם", "ערב", "שבת", "ולמוצאי", "שבת", "נוטלין", "אותה"]) ∧
    (extraSoul «rabbi-shimon-b-lakish» 7 = true ∧ extraSoul «rabbi-shimon-b-lakish» 1 = false ∧ extraSoul «rabbi-shimon-b-lakish» 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShabbatGivenInPrivateAndTheExtraSoul
