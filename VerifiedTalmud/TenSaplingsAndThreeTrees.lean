import VerifiedTalmud.Catalog
/-! 26b:9, 26b:11. At 2,500 square cubits per beit sea the ten shares are 250 apiece. Compare the square of side 32 as the provisional benchmark. Each third is 833 and one third. Use the later discussion’s approximation of a circle at three quarters of its enclosing square. The third falls between the two estimates. -/
namespace Talmud.TenSaplingsAndThreeTrees
open Catalog

def paragraph9 : List String := ["מנא", "ליה", "לעולא", "הא", "אילימא", "מדתנן", "עשר", "נטיעות", "המפוזרות", "בתוך", "בית", "סאה", "חורשין", "כל", "בית", "סאה", "בשבילן", "עד", "ראש", "השנה"]
def paragraph11 : List String := ["ואלא", "מדתנן", "שלשה", "אילנות", "של", "ג'", "בני", "אדם", "הרי", "אלו", "מצטרפין", "וחורשין", "כל"]
def context26bp8 : List String := ["אמר", "עולא", "אילן", "הסמוך", "למצר", "בתוך", "שש", "עשרה", "אמה", "גזלן", "הוא", "ואין", "מביאין", "ממנו", "בכורים"]
def context26bp10 : List String := ["כמה", "הוו", "להו", "תרי", "אלפין", "וחמש", "מאה", "גרמידי", "לכל", "חד", "וחד", "כמה", "מטי", "ליה", "מאתן", "וחמשין", "הא", "לא", "הוי", "דעולא"]
def context27ap1 : List String := ["בית", "סאה", "בשבילן", "כמה", "הוו", "להו", "תרי", "אלפי", "וה'", "מאה", "גרמידי", "לכל", "חד", "כמה", "מטי", "ליה", "תמני", "מאה", "ותלתין", "ותלתא", "ותילתא", "אכתי", "נפישי", "ליה", "דעולא", "לא", "דק"]
def context27ap4 : List String := ["מכדי", "כמה", "מרובע", "יותר", "על", "העיגול", "רביע", "פשו", "להו", "ז'", "מאה", "ושתין", "ותמניא", "אכתי", "פש", "ליה", "פלגא", "דאמתא", "היינו", "דלא", "דק", "ולחומרא", "לא", "דק"]
def words : List String := paragraph9 ++ paragraph11

def plot : Nat := 2500
def squareOfDiameter (radius : Nat) := 2*radius * (2*radius)
def roundEstimate (radius : Nat) := squareOfDiameter radius * 3 / 4

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context26bp8.drop 0).take 2 = ["אמר", "עולא"]) else
  false

theorem ten (portion : Nat) :
    (inPassage «ulla» = true ∧
     (context26bp10.drop 3).take 5 = ["תרי", "אלפין", "וחמש", "מאה", "גרמידי"] ∧
     (words.drop 0).take 4 = ["מנא", "ליה", "לעולא", "הא"] ∧
     (words.drop 6).take 6 = ["עשר", "נטיעות", "המפוזרות", "בתוך", "בית", "סאה"]) ∧
    (10 * portion = plot → portion = 250 ∧ portion < squareOfDiameter 16) := by
  refine ⟨by decide, ?_⟩
  unfold plot squareOfDiameter
  omega

theorem three :
    (inPassage «ulla» = true ∧
     (context27ap1.drop 16).take 5 = ["תמני", "מאה", "ותלתין", "ותלתא", "ותילתא"] ∧
     (context27ap4.drop 10).take 3 = ["מאה", "ושתין", "ותמניא"] ∧
     (words.drop 20).take 4 = ["ואלא", "מדתנן", "שלשה", "אילנות"] ∧
     (words.drop 28).take 5 = ["הרי", "אלו", "מצטרפין", "וחורשין", "כל"]) ∧
    (3 * 833 + 1 = plot ∧ roundEstimate 16 = 768 ∧ 3 * roundEstimate 16 < plot ∧ plot < 3 * squareOfDiameter 16) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenSaplingsAndThreeTrees
