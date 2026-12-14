import VerifiedTalmud.Catalog
/-! 38a:3–4. Take seventy as the stated value of each word. Let j be the start of Jeconiah’s exile, z the exile of Zedekiah and e the last time the earlier exiles were still established. The exposition is attributed to Mar Ukva or to Mari bar Mar. -/
namespace Talmud.SeventyLettersAndTwoExiles
open Catalog

def paragraph3 : List String := ["אמר", "להם", "בניי", "קוצים", "אתם", "מטילין", "לי", "בעיניי", "א\"ל", "רבי", "חייא", "רבי", "אל", "ירע", "בעיניך", "יין", "ניתן", "בשבעים", "אותיות", "וסוד", "ניתן", "בשבעים", "אותיות", "נכנס", "יין", "יצא", "סוד"]
def paragraph4 : List String := ["א\"ר", "חסדא", "אמר", "מר", "עוקבא", "ואמרי", "לה", "א\"ר", "חסדא", "דרש", "מרי", "בר", "מר", "מאי", "דכתיב", "(דניאל", "ט,", "יד)", "וישקד", "ה'", "על", "הרעה", "ויביאה", "עלינו", "כי", "צדיק", "ה'", "אלהינו", "משום", "דצדיק", "ה'", "וישקד", "ה'", "על", "הרעה", "ויביאה", "עלינו", "אין", "צדקה", "עשה", "הקב\"ה", "עם", "ישראל", "שהקדים", "גלות", "צדקיהו", "ועוד", "גלות", "יכניה", "קיימת"]

def words : List String := paragraph3 ++ paragraph4


def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 10).take 1 = ["חייא"]) else
  if p = «rav-chisda» then decide ((words.drop 28).take 1 = ["חסדא"]) else
  if p = «mar-ukva» then decide ((words.drop 31).take 1 = ["עוקבא"]) else
  if p = «mari-bar-mari» then decide ((words.drop 37).take 3 = ["מרי", "בר", "מר"]) else
  if p = «zedekiah» then decide ((words.drop 72).take 1 = ["צדקיהו"]) else
  if p = «jehoiachin» then decide ((words.drop 75).take 1 = ["יכניה"]) else
  false

theorem textualCase (y s : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «mari-bar-mari» = true ∧
     inPassage «zedekiah» = true ∧
     inPassage «jehoiachin» = true ∧
     (words.drop 15).take 8 = ["יין", "ניתן", "בשבעים", "אותיות", "וסוד", "ניתן", "בשבעים", "אותיות"]) ∧
    (y = 70 → s = 70 → y = s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (j z e : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «mari-bar-mari» = true ∧
     inPassage «zedekiah» = true ∧
     inPassage «jehoiachin» = true ∧
     (words.drop 70).take 7 = ["שהקדים", "גלות", "צדקיהו", "ועוד", "גלות", "יכניה", "קיימת"]) ∧
    (j < z → z ≤ e → j < e) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SeventyLettersAndTwoExiles
