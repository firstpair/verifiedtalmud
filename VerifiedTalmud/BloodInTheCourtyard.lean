import VerifiedTalmud.Catalog
/-! 65b:2–3. Rabbi Yehuda wants the mixed blood collected. The Sages have no such need and answer that wading in blood is a praise for the priests. Count blood, ink, milk and honey. -/
namespace Talmud.BloodInTheCourtyard
open Catalog

def paragraph2 : List String := ["תניא", "אמר", "להן", "ר'", "יהודה", "לחכמים", "לדבריכם", "למה", "פוקקין", "את", "העזרה", "אמרו", "לו", "שבח", "הוא", "לבני", "אהרן", "שילכו", "עד", "ארכובותיהם", "בדם"]
def paragraph3 : List String := ["והא", "קא", "חייץ", "לח", "הוא", "ואינו", "חוצץ", "כדתניא", "הדם", "והדיו", "והחלב", "והדבש", "יבשים", "חוצצין", "לחין", "אין", "חוצצין"]

def words : List String := paragraph2 ++ paragraph3
abbrev drainPlugged (toCollectBlood forPraise : Bool) := toCollectBlood || forPraise

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["יהודה", "לחכמים"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["למה", "פוקקין", "את", "העזרה"]) ∧
    (drainPlugged false p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 9 = ["הדם", "והדיו", "והחלב", "והדבש", "יבשים", "חוצצין", "לחין", "אין", "חוצצין"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BloodInTheCourtyard
