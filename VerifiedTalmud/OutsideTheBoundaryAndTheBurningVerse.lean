import VerifiedTalmud.Catalog
/-! 82a:12. For the immediate comparison hold blood outside the inner sanctuary. The contact verse alone leaves the case of pure meat taken out unexplained. In the exchange of Moses and Aaron as expounded at 82a:13–14, either taking meat out or taking blood in would explain burning. Denial of both removes both explanations. Restrict the model to these grounds. -/
namespace Talmud.OutsideTheBoundaryAndTheBurningVerse
open Catalog

def words : List String := ["גמ׳", "בשלמא", "טמא", "כתיב", "(ויקרא", "ז,", "יט)", "והבשר", "אשר", "יגע", "בכל", "טמא", "לא", "יאכל", "באש", "ישרף", "אלא", "יוצא", "מנלן"]

def context82ap13 : List String := ["דכתיב", "(ויקרא", "י,", "יח)", "הן", "לא", "הובא", "את", "דמה", "אל", "הקדש", "פנימה", "אמר", "לו", "משה", "לאהרן", "מדוע", "לא", "אכלתם", "את", "החטאת", "שמא", "נכנס", "דמה", "לפני", "ולפנים", "אמר", "לו", "לאו"]
def context82ap14 : List String := ["אמר", "לו", "שמא", "חוץ", "למחיצתה", "יצתה", "אמר", "לו", "לאו", "בקודש", "היתה", "אמר", "לו", "אי", "בקודש", "היתה", "והן", "לא", "הובא", "את", "דמה", "אל", "הקדש", "פנימה", "מדוע", "לא", "אכלתם", "אותה", "מכלל", "דאי", "נפקא", "אי", "נמי", "עייל", "דמה", "לפנים", "בת", "שריפה", "היא"]
def burn (impure outside bloodInside : Bool) := impure || outside || bloodInside
def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((context82ap13.drop 14).take 1 = ["משה"]) else
  if p = «aaron» then decide ((context82ap13.drop 15).take 1 = ["לאהרן"]) else
  false

theorem textualCase (impure outside : Bool) :
    ((words.drop 1).take 3 = ["בשלמא", "טמא", "כתיב"] ∧
     (words.drop 7).take 9 = ["והבשר", "אשר", "יגע", "בכל", "טמא", "לא", "יאכל", "באש", "ישרף"] ∧
     (words.drop 16).take 3 = ["אלא", "יוצא", "מנלן"]) ∧
    (burn impure outside false ≠ impure ↔ impure = false ∧ outside = true) := by
  refine ⟨by decide, ?_⟩
  cases impure <;> cases outside <;> decide

theorem consequence (meatOut bloodIn : Bool) :
    (inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 16).take 3 = ["אלא", "יוצא", "מנלן"]) ∧
    (((context82ap14.drop 28).take 11 = ["מכלל", "דאי", "נפקא", "אי", "נמי", "עייל", "דמה", "לפנים", "בת", "שריפה", "היא"]) ∧ (burn false meatOut bloodIn = false ↔ meatOut = false ∧ bloodIn = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases meatOut <;> cases bloodIn <;> decide

end Talmud.OutsideTheBoundaryAndTheBurningVerse
