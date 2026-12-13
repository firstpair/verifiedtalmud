import VerifiedTalmud.Catalog
/-! 92a:11. Rav Yirmeyah bar Abba reads the three branches as three annual festivals. Count calendar occasions across full years. A partial year can add at most two occasions before the next complete cycle. Integer division recovers the number of complete cycles. -/
namespace Talmud.ThreePilgrimagesEachYear
open Catalog

def words : List String := ["רבי", "ירמיה", "בר", "אבא", "אמר", "גפן", "אלו", "ישראל", "וכן", "הוא", "אומר", "(תהלים", "פ,", "ט)", "גפן", "ממצרים", "תסיע", "שלשה", "שריגים", "אלו", "שלשה", "רגלים", "שישראל", "עולין", "בהן", "בכל", "שנה", "ושנה", "והיא", "כפורחת", "עלתה", "נצה", "הגיע", "זמנן", "של", "ישראל", "לפרות", "ולרבות", "וכן", "הוא", "אומר", "(שמות", "א,", "ז)", "ובני", "ישראל", "פרו", "וישרצו"]

def occasions (years : Nat) := 3 * years

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 1).take 3 = ["ירמיה", "בר", "אבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 17).take 5 = ["שלשה", "שריגים", "אלו", "שלשה", "רגלים"] ∧
     (words.drop 25).take 3 = ["בכל", "שנה", "ושנה"]) ∧
    (a ≤ b → occasions b - occasions a = occasions (b - a)) := by
  refine ⟨by decide, ?_⟩
  unfold occasions
  omega

theorem consequence (y r : Nat) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 20).take 5 = ["שלשה", "רגלים", "שישראל", "עולין", "בהן"] ∧
     (words.drop 25).take 3 = ["בכל", "שנה", "ושנה"]) ∧
    (r < 3 → (occasions y + r) / 3 = y) := by
  refine ⟨by decide, ?_⟩
  unfold occasions
  omega

end Talmud.ThreePilgrimagesEachYear
