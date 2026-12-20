import VerifiedTalmud.Catalog
/-! 56a:16. Compare the inference from the added conjunction with the reading of Rabbi Aḥiyya’s teaching that contrasts the two officials. Either would supply the location rule for the receiver. Use two requirement flags, first for the slaughterer’s position and then for the receiver’s. With the prefix unavailable only the preceding contrast yields the desired asymmetry. -/
namespace Talmud.WhereTheBloodReceiverStands
open Catalog

def words : List String := ["מקבל", "מלקח", "ולקח", "נפקא", "לקח", "ולקח", "לא", "משמע", "ליה:"]
def context56ap6 : List String := ["מדרבי", "אחייה", "נפקא", "דתניא", "רבי", "אחייה", "אומר", "(ויקרא", "א,", "יא)", "ושחט", "אותו", "על", "ירך", "המזבח", "צפונה", "מה", "ת\"ל"]
def context56ap15 : List String := ["אלא", "לעולם", "כדקאמרינן", "מעיקרא", "אותו", "בצפון", "ואין", "השוחט", "בצפון", "ודקא", "קשיא", "לך", "מדר'", "אחייה", "נפקא", "דר'", "אחייה", "לאו", "למעוטי", "שוחט", "בצפון", "הוא", "דאתא", "אלא", "הכי", "קאמר", "אין", "השוחט", "בצפון", "אבל", "מקבל", "בצפון"]


def covered (takesPrefix acceptsContrast : Bool) := takesPrefix || acceptsContrast
def locations (slaughterer receiver : Bool) : Bool × Bool := (slaughterer, receiver)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-ahiyya» then decide ((context56ap6.drop 4).take 3 = ["רבי", "אחייה", "אומר"]) else
  false

theorem otherDerivation (c : Bool) :
    (inPassage «rebbi-ahiyya» = true ∧
     (context56ap15.drop 26).take 6 = ["אין", "השוחט", "בצפון", "אבל", "מקבל", "בצפון"] ∧
     (words.drop 0).take 4 = ["מקבל", "מלקח", "ולקח", "נפקא"]) ∧
    (covered true c ≠ covered false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem neededContrast (c : Bool) :
    (inPassage «rebbi-ahiyya» = true ∧
     (context56ap15.drop 4).take 5 = ["אותו", "בצפון", "ואין", "השוחט", "בצפון"] ∧
     (context56ap15.drop 26).take 6 = ["אין", "השוחט", "בצפון", "אבל", "מקבל", "בצפון"] ∧
     (words.drop 4).take 5 = ["לקח", "ולקח", "לא", "משמע", "ליה:"]) ∧
    (locations false (covered false c) = (false,true) ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhereTheBloodReceiverStands
