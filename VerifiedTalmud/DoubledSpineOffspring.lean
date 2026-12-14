import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 43b:15–16. A true flag marks a truly doubled spine. The reply reads the other teaching as a crooked spine, which is not doubled. -/
namespace Talmud.DoubledSpineOffspring
open Catalog

def paragraph15 : List String := ["רבי", "דוסא", "אומר", "כו':", "למימרא", "דחיי", "והא", "איתמר", "המפלת", "בריה", "שיש", "לה", "שני", "גבין", "ושתי", "שדראות", "ואמר", "רב", "באשה", "אינו", "וולד", "בבהמה", "אסור", "באכילה"]
def paragraph16 : List String := ["כבר", "רמא", "ניהליה", "רב", "שימי", "בר", "חייא", "לרב", "וא\"ל", "שימי", "את", "אלא", "בששדרתו", "עקומה:"]

def words : List String := paragraph15 ++ paragraph16
abbrev viable (doubled : Bool) := !doubled

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-hiyya» then decide ((words.drop 28).take 3 = ["שימי", "בר", "חייא"]) else
  if p = «rav» then decide ((words.drop 16).take 3 = ["ואמר", "רב", "באשה"]) else
  if p = «rabbi-dosa-b-harkinas» then decide ((words.drop 0).take 2 = ["רבי", "דוסא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-shimi-b-hiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-dosa-b-harkinas» = true ∧
     (words.drop 12).take 4 = ["שני", "גבין", "ושתי", "שדראות"] ∧
     (words.drop 18).take 6 = ["באשה", "אינו", "וולד", "בבהמה", "אסור", "באכילה"]) ∧
    (viable true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-shimi-b-hiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-dosa-b-harkinas» = true ∧
     (words.drop 35).take 3 = ["אלא", "בששדרתו", "עקומה:"]) ∧
    (viable d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DoubledSpineOffspring
