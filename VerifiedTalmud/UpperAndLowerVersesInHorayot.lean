import VerifiedTalmud.Catalog
/-! 8a:15. Restrict attention to an unwitting violation of a kind carrying karet if deliberate. In the argument following Rabbi Yehoshua ben Levi’s teaching, the lower verse covers three of the four parties. Transfer the individual test to the upper verse about the public. This preserves the restriction on the offense independently of whether the analogy concerns idolatry or another commandment. Other requirements for public liability are held fixed. -/
namespace Talmud.UpperAndLowerVersesInHorayot
open Catalog

def words : List String := ["אשכחן", "יחיד", "נשיא", "ומשיח", "בין", "בעבודת", "כוכבים", "בין", "בשאר", "מצות", "צבור", "מנלן", "יליף", "עליון", "מתחתון"]
def context8ap14 : List String := ["נפקא", "להו", "מדמתני", "ליה", "ר'", "יהושע", "בן", "לוי", "לבריה", "(במדבר", "טו,", "כט)", "תורה", "אחת", "יהיה", "לכם", "לעושה", "בשגגה", "והנפש", "אשר", "תעשה", "ביד", "רמה", "וגו'", "הוקשה", "כל", "התורה", "כולה", "לעבודת", "כוכבים", "מה", "עבודת", "כוכבים", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת", "אף", "כאן", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת"]


inductive Party where
  | individual | ruler | priest | publicBody
  deriving DecidableEq
open Party
def lower : Party → Bool
  | publicBody => false
  | _ => true
def scope (p : Party) (transfer karet unwitting : Bool) :=
  (lower p || transfer) && karet && unwitting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((context8ap14.drop 4).take 4 = ["ר'", "יהושע", "בן", "לוי"]) else
  false

theorem missingCase (p : Party) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (context8ap14.drop 35).take 5 = ["זדונו", "כרת", "ועל", "שגגתו", "חטאת"] ∧
     (words.drop 0).take 4 = ["אשכחן", "יחיד", "נשיא", "ומשיח"] ∧
     (words.drop 10).take 2 = ["צבור", "מנלן"]) ∧
    (scope p false true true = false ↔ p = publicBody) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem transfer (k u : Bool) :
    ((context8ap14.drop 35).take 5 = ["זדונו", "כרת", "ועל", "שגגתו", "חטאת"] ∧
     (words.drop 12).take 3 = ["יליף", "עליון", "מתחתון"]) ∧
    (scope publicBody true k u = scope individual false k u ∧ (scope publicBody true k u ≠ scope publicBody false k u ↔ k = true ∧ u = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases u <;> decide

end Talmud.UpperAndLowerVersesInHorayot
