import VerifiedTalmud.Catalog
/-! 8a:6–8. Only for a matter whose intentional violation is karet and whose unwitting violation brings a sin offering; the anointed priest and the king learn from the community. The flags mark each condition. Rabbi, Rabbi Yehuda HaNasi; anyone the model marks as so deriving is he. -/
namespace Talmud.KaretAndSinOfferingForTheCourt
open Catalog

def paragraph6 : List String := ["דתניא", "רבי", "אומר", "נאמר", "כאן", "(ויקרא", "ד,", "יד)", "עליה", "ונאמר", "להלן", "(ויקרא", "יח,", "יח)", "עליה", "מה", "להלן", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת", "אף", "כאן", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת"]
def paragraph7 : List String := ["אשכחן", "צבור", "משיח", "מנלן", "לאשמת", "העם", "הרי", "משיח", "כצבור"]
def paragraph8 : List String := ["נשיא", "יליף", "מצות", "מצות", "כתיב", "גבי", "נשיא", "(ויקרא", "ד,", "כב)", "ועשה", "אחת", "מכל", "מצות", "ה'", "וכתיב", "בצבור", "(ויקרא", "ד,", "יג)", "ועשו", "אחת", "מכל", "מצות", "מה", "צבור", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת", "אף", "נשיא", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev liable (karetIfIntentional offeringIfUnwitting : Bool) : Bool := karetIfIntentional && offeringIfUnwitting
abbrev derives (p : Person) : Bool := decide (p = «rabi»)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 4 = ["רבי", "אומר", "נאמר", "כאן"]) else
  false

theorem textualCase (k o : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 17).take 5 = ["דבר", "שזדונו", "כרת", "ושגגתו", "חטאת"]) ∧
    (liable true true = true ∧ liable k false = false ∧ liable false o = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases o <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["דתניא", "רבי", "אומר", "נאמר", "כאן"]) ∧
    (∀ p : Person, derives p = true → p = «rabi») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.KaretAndSinOfferingForTheCourt
