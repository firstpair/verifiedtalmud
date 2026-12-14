import VerifiedTalmud.Catalog
/-! 49a:5–6. The first flag marks a lung eaten as it is, the second a lung prepared with substances. The lung is sold apart from the goose only if its benefit comes from treatment: were it eaten plain, one would buy the whole goose instead. A goose costs one zuz and its lung four. Paying more for the lung alone makes sense only if its benefit needs treatment with substances, so Rabbi Yoḥanan’s statement refers to a treated lung. -/
namespace Talmud.GooseLungBoughtForTreatment
open Catalog

def paragraph5 : List String := ["א\"ר", "יוחנן", "למה", "נקרא", "שמה", "ריאה", "שמאירה", "את", "העינים", "איבעיא", "להו", "לאכילה", "או", "ע\"י", "סמנין"]
def paragraph6 : List String := ["ת\"ש", "דאמר", "רב", "הונא", "בר", "יהודה", "אווזא", "בזוזא", "וריאה", "דידה", "בארבעה", "ואי", "ס\"ד", "לאכילה", "לינקט", "בזוזא", "וליכול", "אלא", "ע\"י", "סמנין"]

def words : List String := paragraph5 ++ paragraph6
abbrev pricedApart (eatenPlain treated : Bool) : Bool := !eatenPlain && treated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 17).take 4 = ["רב", "הונא", "בר", "יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-huna-bar-yehuda» = true ∧
     (words.drop 2).take 7 = ["למה", "נקרא", "שמה", "ריאה", "שמאירה", "את", "העינים"]) ∧
    (pricedApart true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-huna-bar-yehuda» = true ∧
     (words.drop 21).take 5 = ["אווזא", "בזוזא", "וריאה", "דידה", "בארבעה"]) ∧
    (pricedApart e true = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.GooseLungBoughtForTreatment
