import VerifiedTalmud.Catalog
/-! 14a:9–10. The verse’s “mighty” are read as Abraham, Isaac and Jacob. The clauses concern being counted with the dead of the wilderness, atoning for the golden calf and praying for sinners. -/
namespace Talmud.MightyAsPatriarchs
open Catalog

def paragraph9 : List String := ["לכן", "אחלק", "לו", "ברבים", "יכול", "כאחרונים", "ולא", "כראשונים", "ת\"ל", "ואת", "עצומים", "יחלק", "שלל", "כאברהם", "יצחק", "ויעקב", "שהן", "עצומים", "בתורה", "ובמצות", "תחת", "אשר", "הערה", "למות", "נפשו", "שמסר", "עצמו", "למיתה", "שנאמר", "(שמות", "לב,", "לב)", "ואם", "אין", "מחני", "נא", "וגו'"]
def paragraph10 : List String := ["ואת", "פושעים", "נמנה", "שנמנה", "עם", "מתי", "מדבר", "והוא", "חטא", "רבים", "נשא", "שכיפר", "על", "מעשה", "העגל", "ולפושעים", "יפגיע", "שביקש", "רחמים", "על", "פושעי", "ישראל", "שיחזרו", "בתשובה", "ואין", "פגיעה", "אלא", "תפלה", "שנאמר", "(ירמיהו", "ז,", "טז)", "ואתה", "אל", "תתפלל", "בעד", "העם", "הזה", "ואל", "תשא", "בעדם", "רנה", "ותפלה", "ואל", "תפגע", "בי"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 13).take 1 = ["כאברהם"]) else
  if p = «isaac» then decide ((words.drop 14).take 1 = ["יצחק"]) else
  if p = «jacob» then decide ((words.drop 15).take 1 = ["ויעקב"]) else
  false

theorem textualCase (a i j : Nat) :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 13).take 7 = ["כאברהם", "יצחק", "ויעקב", "שהן", "עצומים", "בתורה", "ובמצות"]) ∧
    (a = 1 → i = 1 → j = 1 → a + i + j = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Nat) :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 37).take 3 = ["ואת", "פושעים", "נמנה"] ∧
     (words.drop 44).take 4 = ["והוא", "חטא", "רבים", "נשא"] ∧
     (words.drop 52).take 2 = ["ולפושעים", "יפגיע"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MightyAsPatriarchs
