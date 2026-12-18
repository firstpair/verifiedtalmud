import VerifiedTalmud.Catalog
/-! 91a:10. The Egyptians argue before Alexander of Macedon. Geviha ben Pesisa answers from 91a:11 with a claim for wages. Measure both in silver. The remainder owed is truncated at zero. The counterclaim offsets the loan completely when it is at least as large. -/
namespace Talmud.TheEgyptianClaimBeforeAlexander
open Catalog

def words : List String := ["שוב", "פעם", "אחת", "באו", "בני", "מצרים", "לדון", "עם", "ישראל", "לפני", "אלכסנדרוס", "מוקדון", "אמרו", "לו", "הרי", "הוא", "אומר", "(שמות", "יב,", "לו)", "וה'", "נתן", "את", "חן", "העם", "בעיני", "מצרים", "וישאילום", "תנו", "לנו", "כסף", "וזהב", "שנטלתם", "ממנו"]

def context91ap10 : List String := ["שוב", "פעם", "אחת", "באו", "בני", "מצרים", "לדון", "עם", "ישראל", "לפני", "אלכסנדרוס", "מוקדון", "אמרו", "לו", "הרי", "הוא", "אומר", "(שמות", "יב,", "לו)", "וה'", "נתן", "את", "חן", "העם", "בעיני", "מצרים", "וישאילום", "תנו", "לנו", "כסף", "וזהב", "שנטלתם", "ממנו"]
def context91ap11 : List String := ["אמר", "גביהא", "בן", "פסיסא", "לחכמים", "תנו", "לי", "רשות", "ואלך", "ואדון", "עמהן", "לפני", "אלכסנדרוס", "אם", "ינצחוני", "אמרו", "להם", "הדיוט", "שבנו", "נצחתם", "ואם", "אני", "אנצח", "אותם", "אמרו", "להם", "תורת", "משה", "רבינו", "נצחתכם", "נתנו", "לו", "רשות", "והלך", "ודן", "עמהן"]
abbrev owed2160 (loan wages : Nat) := loan - wages
def inPassage (p : Person) : Bool :=
  if p = «alexander» then decide ((context91ap10.drop 10).take 2 = ["אלכסנדרוס", "מוקדון"]) else
  if p = «gevia-ben-pesisa» then decide ((context91ap11.drop 1).take 3 = ["גביהא", "בן", "פסיסא"]) else
  false

theorem textualCase (l w : Nat) :
    (inPassage «alexander» = true ∧
     inPassage «gevia-ben-pesisa» = true ∧
     (words.drop 28).take 6 = ["תנו", "לנו", "כסף", "וזהב", "שנטלתם", "ממנו"]) ∧
    (0 < owed2160 l w ↔ w < l) := by
  refine ⟨by decide, ?_⟩
  unfold owed2160
  omega

theorem consequence (l w : Nat) :
    (inPassage «alexander» = true ∧
     inPassage «gevia-ben-pesisa» = true ∧
     (words.drop 27).take 5 = ["וישאילום", "תנו", "לנו", "כסף", "וזהב"]) ∧
    (l ≤ w → owed2160 l w = 0) := by
  refine ⟨by decide, ?_⟩
  unfold owed2160
  omega

end Talmud.TheEgyptianClaimBeforeAlexander
