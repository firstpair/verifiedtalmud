import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 21b:10. After the Hasmonean victory the search yielded one sealed jar. Compare the one day of expected light with the eight reported days. The arithmetic does not explain the miracle. Count elapsed days from the twenty-fifth of Kislev, starting at zero. This avoids assuming a particular length for Kislev. -/
namespace Talmud.TheSealedJarAndTheEightDays
open Catalog

def words : List String := ["מאי", "חנוכה", "דתנו", "רבנן", "בכ\"ה", "בכסליו", "יומי", "דחנוכה", "תמניא", "אינון", "דלא", "למספד", "בהון", "ודלא", "להתענות", "בהון", "שכשנכנסו", "יוונים", "להיכל", "טמאו", "כל", "השמנים", "שבהיכל", "וכשגברה", "מלכות", "בית", "חשמונאי", "ונצחום", "בדקו", "ולא", "מצאו", "אלא", "פך", "אחד", "של", "שמן", "שהיה", "מונח", "בחותמו", "של", "כהן", "גדול", "ולא", "היה", "בו", "אלא", "להדליק", "יום", "אחד", "נעשה", "בו", "נס", "והדליקו", "ממנו", "שמונה", "ימים", "לשנה", "אחרת", "קבעום", "ועשאום", "ימים", "טובים", "בהלל", "והודאה"]

abbrev day1718 (offset : Nat) := offset < 8

def inPassage (p : Person) : Bool :=
  if p = «hasmonean-dynasty» then decide ((words.drop 25).take 2 = ["בית", "חשמונאי"]) else
  false

theorem textualCase (expected actual extra : Nat) :
    (inPassage «hasmonean-dynasty» = true ∧
     (words.drop 42).take 7 = ["ולא", "היה", "בו", "אלא", "להדליק", "יום", "אחד"] ∧
     (words.drop 52).take 4 = ["והדליקו", "ממנו", "שמונה", "ימים"]) ∧
    (expected = 1 → actual = 8 → (actual = expected + extra ↔ extra = 7)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Nat) :
    (inPassage «hasmonean-dynasty» = true ∧
     (words.drop 4).take 6 = ["בכ\"ה", "בכסליו", "יומי", "דחנוכה", "תמניא", "אינון"] ∧
     (words.drop 56).take 3 = ["לשנה", "אחרת", "קבעום"]) ∧
    (day1718 d ∧ ¬ day1718 (d+1) ↔ d = 7) := by
  refine ⟨by decide, ?_⟩
  unfold day1718
  omega

end Talmud.TheSealedJarAndTheEightDays
