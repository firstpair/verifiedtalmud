import VerifiedTalmud.Catalog
/-! 93a:1–2. Three men were thrown in and a fourth figure appeared with them. The flags mark having such a God and nevertheless bowing to the image. The reproach needs both. -/
namespace Talmud.FourInTheFurnace
open Catalog

def paragraph1 : List String := ["גדולים", "צדיקים", "יותר", "ממלאכי", "השרת", "שנאמר", "(דניאל", "ג,", "כה)", "ענה", "ואמר", "הא", "אנא", "חזי", "גוברין", "ארבעה", "שריין", "מהלכין", "בגו", "נורא", "וחבל", "לא", "איתי", "בהון", "ורויה", "די", "רביעאה", "דמה", "לבר", "אלהין"]
def paragraph2 : List String := ["אמר", "ר'", "תנחום", "בר", "חנילאי", "בשעה", "שיצאו", "חנניה", "מישאל", "ועזריה", "מכבשן", "האש", "באו", "כל", "אומות", "העולם", "וטפחו", "לשונאיהן", "של", "ישראל", "על", "פניהם", "אמרו", "להם", "יש", "לכם", "אלוה", "כזה", "ואתם", "משתחוים", "לצלם", "מיד", "פתחו", "ואמרו", "(דניאל", "ט,", "ז)", "לך", "ה'", "הצדקה", "ולנו", "בושת", "הפנים", "כיום", "הזה"]

def words : List String := paragraph1 ++ paragraph2
abbrev rebuked (hasSuchGod bowsToImage : Bool) := hasSuchGod && bowsToImage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tanchum-b-chanilai» then decide ((words.drop 32).take 3 = ["תנחום", "בר", "חנילאי"]) else
  if p = «chananiah-mishael-and-azariah» then decide ((words.drop 37).take 3 = ["חנניה", "מישאל", "ועזריה"]) else
  false

theorem textualCase (men angel : Nat) :
    (inPassage «rabbi-tanchum-b-chanilai» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     (words.drop 14).take 2 = ["גוברין", "ארבעה"]) ∧
    (men = 3 → angel = 1 → men + angel = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g b : Bool) :
    (inPassage «rabbi-tanchum-b-chanilai» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     (words.drop 54).take 7 = ["יש", "לכם", "אלוה", "כזה", "ואתם", "משתחוים", "לצלם"]) ∧
    (rebuked g b = true ↔ g = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases b <;> decide

end Talmud.FourInTheFurnace
