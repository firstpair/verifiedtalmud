import VerifiedTalmud.Catalog
/-! 17b:15–16. Code 1 means the animal is offered, 0 that it is left to die. The flag says the source animal was a sin offering. Substitutes and offspring of burnt and peace offerings are brought to the Temple and offered; those of a sin offering are left to die. “You shall offer your burnt offerings” requires treating the substitute like a burnt offering and the offspring of a peace offering like a peace offering: whenever the source is not a sin offering, the derived animal is offered. -/
namespace Talmud.SubstitutesTreatedLikeTheirSource
open Catalog

def paragraph15 : List String := ["(דברים", "יב,", "כו)", "רק", "קדשיך", "אלו", "תמורות", "אשר", "יהיו", "לך", "אלו", "הוולדות", "תשא", "ובאת"]
def paragraph16 : List String := ["יכול", "יכניסנו", "לבית", "הבחירה", "וימנע", "מהם", "מים", "ומזון", "כדי", "שימותו", "ת\"ל", "(דברים", "יב,", "כז)", "ועשית", "עולותיך", "הבשר", "והדם", "כדרך", "שאתה", "נוהג", "בעולה", "אתה", "נוהג", "בתמורה", "כדרך", "שאתה", "נוהג", "בשלמים", "אתה", "נוהג", "בוולדי", "שלמים", "ובתמורה"]

def words : List String := paragraph15 ++ paragraph16
abbrev handling (derived parentIsSinOffering : Bool) : Nat := if derived && parentIsSinOffering then 0 else 1

theorem textualCase (s : Bool) :
    ((words.drop 3).take 9 = ["רק", "קדשיך", "אלו", "תמורות", "אשר", "יהיו", "לך", "אלו", "הוולדות"]) ∧
    (handling true s = (if s then 0 else 1)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    ((words.drop 32).take 7 = ["כדרך", "שאתה", "נוהג", "בעולה", "אתה", "נוהג", "בתמורה"]) ∧
    (handling d false = 1 ∧ handling true true = 0) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SubstitutesTreatedLikeTheirSource
