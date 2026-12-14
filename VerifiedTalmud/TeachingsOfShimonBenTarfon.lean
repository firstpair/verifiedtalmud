import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 47b:2–6. The flag distinguishes the two parties. This is the use Rav and Shmuel make of the verse. Count the oath, the warning to a procurer, the murmuring in the tents and the saying about the Euphrates as one each. -/
namespace Talmud.TeachingsOfShimonBenTarfon
open Catalog

def paragraph2 : List String := ["ורב", "ושמואל", "האי", "שבועת", "ה'", "מאי", "קא", "דרשי", "ביה"]
def paragraph3 : List String := ["מיבעי", "ליה", "לכדתניא", "שמעון", "בן", "טרפון", "אומר", "שבועת", "ה'", "תהיה", "בין", "שניהם", "מלמד", "שהשבועה", "חלה", "על", "שניהם"]
def paragraph4 : List String := ["שמעון", "בן", "טרפון", "אומר", "אזהרה", "לעוקב", "אחר", "נואף", "מנין", "ת\"ל", "(שמות", "כ,", "יג)", "לא", "תנאף", "לא", "תנאיף"]
def paragraph5 : List String := ["(דברים", "א,", "כז)", "ותרגנו", "באהליכם", "שמעון", "בן", "טרפון", "אומר", "תרתם", "וגיניתם", "באהלו", "של", "מקום"]
def paragraph6 : List String := ["(דברים", "א,", "ז)", "עד", "הנהר", "הגדול", "נהר", "פרת", "שמעון", "בן", "טרפון", "אומר", "קרב", "לגבי", "דהינא", "ואידהן", "דבי", "רבי", "ישמעאל", "תנא", "עבד", "מלך", "כמלך:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev oathRestsOn (_claimant : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ורב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["ושמואל"]) else
  if p = «shimon-b-tarfon» then decide ((words.drop 12).take 3 = ["שמעון", "בן", "טרפון"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «shimon-b-tarfon» = true ∧
     (words.drop 21).take 5 = ["מלמד", "שהשבועה", "חלה", "על", "שניהם"]) ∧
    (oathRestsOn p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «shimon-b-tarfon» = true ∧
     (words.drop 30).take 5 = ["אזהרה", "לעוקב", "אחר", "נואף", "מנין"] ∧
     (words.drop 52).take 5 = ["תרתם", "וגיניתם", "באהלו", "של", "מקום"] ∧
     (words.drop 69).take 4 = ["קרב", "לגבי", "דהינא", "ואידהן"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TeachingsOfShimonBenTarfon
