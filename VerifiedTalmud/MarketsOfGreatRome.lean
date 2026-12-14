import VerifiedTalmud.Catalog
/-! 6b:11–12. Multiply the sides as stated, in square parasangs and in square mil. Three thousand bathhouses and five hundred windows. -/
namespace Talmud.MarketsOfGreatRome
open Catalog

def paragraph11 : List String := ["אמר", "עולא", "איטליא", "של", "יון", "זה", "כרך", "גדול", "של", "רומי", "והויא", "תלת", "מאה", "פרסה", "על", "תלת", "מאה", "פרסה", "ויש", "בה", "שס\"ה", "שווקים", "כמנין", "ימות", "החמה", "וקטן", "שבכולם", "של", "מוכרי", "עופות", "והויא", "ששה", "עשר", "מיל", "על", "ששה", "עשר", "מיל", "ומלך", "סועד", "בכל", "יום", "באחד", "מהן"]
def paragraph12 : List String := ["והדר", "בה", "אע\"פ", "שאינו", "נולד", "בה", "נוטל", "פרס", "מבית", "המלך", "והנולד", "בה", "אע\"פ", "שאינו", "דר", "בה", "נוטל", "פרס", "מבית", "המלך", "ושלשת", "אלפים", "בי", "בני", "יש", "בו", "וחמש", "מאות", "חלונות", "מעלין", "עשן", "חוץ", "לחומה", "צדו", "אחד", "ים", "וצדו", "אחד", "הרים", "וגבעות", "צדו", "אחד", "מחיצה", "של", "ברזל", "וצדו", "אחד", "חולסית", "ומצולה:"]

def words : List String := paragraph11 ++ paragraph12


def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase (side market : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 11).take 7 = ["תלת", "מאה", "פרסה", "על", "תלת", "מאה", "פרסה"] ∧
     (words.drop 31).take 7 = ["ששה", "עשר", "מיל", "על", "ששה", "עשר", "מיל"]) ∧
    (side = 300 → market = 16 → 300 * side = 90000 ∧ 16 * market = 256) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (baths windows : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 64).take 9 = ["ושלשת", "אלפים", "בי", "בני", "יש", "בו", "וחמש", "מאות", "חלונות"]) ∧
    (baths = 3000 → windows = 500 → baths = 6 * windows) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MarketsOfGreatRome
