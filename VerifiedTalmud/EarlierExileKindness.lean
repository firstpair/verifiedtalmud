import VerifiedTalmud.Catalog
/-! 88a:20–22. Let j and z be the times of the two exiles. The earlier exiles were still present when the later ones arrived. The verse gives one thousand. -/
namespace Talmud.EarlierExileKindness
open Catalog

def paragraph20 : List String := ["אמר", "רב", "חסדא", "אמר", "מר", "עוקבא", "ואמרי", "לה", "אמר", "רב", "חסדא", "[אמר", "רבי", "ירמיה]", "דרש", "מרימר", "מאי", "דכתיב", "(דניאל", "ט,", "יד)", "וישקוד", "ה'", "על", "הרעה", "ויביאה", "עלינו", "כי", "צדיק", "ה'", "אלהינו", "משום", "דצדיק", "ה'", "אלהינו", "וישקוד", "ה'", "על", "הרעה", "ויביאה", "עלינו"]
def paragraph21 : List String := ["אלא", "צדקה", "עשה", "הקדוש", "ברוך", "הוא", "עם", "ישראל", "שהגלה", "גלות", "צדקיהו", "ועדיין", "גלות", "יכניה", "קיימת", "דכתיב", "ביה", "בגלות", "יכניה", "(מלכים", "ב", "כד,", "טז)", "החרש", "והמסגר", "אלף"]
def paragraph22 : List String := ["חרש", "שבשעה", "שפותחין", "נעשו", "הכל", "כחרשין", "מסגר", "כיון", "שסוגרין", "שוב", "אינן", "פותחין", "וכמה", "אלף"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22


def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «mar-ukva» then decide ((words.drop 4).take 2 = ["מר", "עוקבא"]) else
  if p = «zedekiah» then decide ((words.drop 51).take 1 = ["צדקיהו"]) else
  if p = «jehoiachin» then decide ((words.drop 54).take 1 = ["יכניה"]) else
  false

theorem textualCase (j z : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «zedekiah» = true ∧
     inPassage «jehoiachin» = true ∧
     (words.drop 49).take 7 = ["שהגלה", "גלות", "צדקיהו", "ועדיין", "גלות", "יכניה", "קיימת"]) ∧
    (j < z → j ≠ z ∧ ¬ z ≤ j) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «zedekiah» = true ∧
     inPassage «jehoiachin» = true ∧
     (words.drop 79).take 2 = ["וכמה", "אלף"]) ∧
    (n = 1000 → n = 10 * 100) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EarlierExileKindness
