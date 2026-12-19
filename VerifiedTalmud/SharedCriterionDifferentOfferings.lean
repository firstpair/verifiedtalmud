import VerifiedTalmud.Catalog
/-! 9a:4–8. In Rabbi Yehuda HaNasi’s derivation the anointed priest follows the community, and the two other parties are linked by the repeated term for commandments. Transfer the combination of excision for willfulness and a sin offering for error. For idolatry the joined clauses share that condition. Count burnt offerings and sin offerings in that order. Only the communal case adds a bull for a burnt offering. The pair counts animals without representing their sex. -/
namespace Talmud.SharedCriterionDifferentOfferings
open Catalog

def paragraph4 : List String := ["אשכחן", "צבור", "משיח", "מנלן", "דכתיב", "במשיח", "(ויקרא", "ד,", "ג)", "לאשמת", "העם", "הרי", "משיח", "כצבור"]
def paragraph5 : List String := ["יחיד", "ונשיא", "אתיא", "מצות", "מצות"]
def paragraph6 : List String := ["ולא", "בעבודת", "כוכבים", "אלא", "על", "דבר", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת", "צבור", "בעבודת", "כוכבים", "יליף", "מעיני", "מעיני"]
def paragraph7 : List String := ["יחיד", "נשיא", "ומשיח", "(במדבר", "טו,", "כז)", "מואם", "נפש", "אחת", "אחד", "יחיד", "ואחד", "נשיא", "ואחד", "משיח", "במשמע", "וי\"ו", "מוסיף", "על", "ענין", "ראשון"]
def paragraph8 : List String := ["וילמד", "תחתון", "מן", "העליון"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
def context9ap3 : List String := ["דת\"ר", "(ויקרא", "ד,", "יד)", "ונודעה", "החטאת", "אשר", "חטאו", "עליה", "רבי", "אומר", "נאמר", "כאן", "עליה", "ונאמר", "להלן", "עליה", "מה", "להלן", "דבר", "שחייבים", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת", "אף", "כאן", "דבר", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת"]
def context9ap2 : List String := ["ובעבודת", "כוכבים", "יחיד", "נשיא", "ומשיח", "מביאין", "שעירה", "צבור", "מביאים", "פר", "ושעיר", "פר", "לעולה", "ושעיר", "לחטאת", "מה\"מ"]
inductive Party where
  | publicBody | anointed | leader | individual
  deriving DecidableEq
def withinRule (_party : Party) (willful unwitting : Bool) := willful && unwitting
def idolOffering : Party → Nat × Nat
  | .publicBody => (1, 1)
  | _ => (0, 1)
def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context9ap3.drop 9).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (p : Party) (a b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 11).take 3 = ["הרי", "משיח", "כצבור"] ∧
     (words.drop 14).take 5 = ["יחיד", "ונשיא", "אתיא", "מצות", "מצות"]) ∧
    (((context9ap3.drop 19).take 8 = ["דבר", "שחייבים", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת"]) ∧ (withinRule p a b = withinRule .publicBody a b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (p : Party) :
    (inPassage «rabi» = true ∧
     (words.drop 32).take 6 = ["צבור", "בעבודת", "כוכבים", "יליף", "מעיני", "מעיני"] ∧
     (words.drop 54).take 5 = ["וי\"ו", "מוסיף", "על", "ענין", "ראשון"] ∧
     (words.drop 59).take 4 = ["וילמד", "תחתון", "מן", "העליון"]) ∧
    (((context9ap3.drop 19).take 8 = ["דבר", "שחייבים", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת"] ∧ (context9ap2.drop 2).take 9 = ["יחיד", "נשיא", "ומשיח", "מביאין", "שעירה", "צבור", "מביאים", "פר", "ושעיר"]) ∧ ((idolOffering p).2 = 1 ∧ ((idolOffering p).1 = 1 ↔ p = .publicBody))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SharedCriterionDifferentOfferings
