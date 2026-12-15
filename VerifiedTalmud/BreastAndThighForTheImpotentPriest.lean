import VerifiedTalmud.Catalog
/-! 81a:8–9. First flag: the sacred food is of Torah law (the breast and thigh of peace offerings, or teruma when the Temple stands); second: the view of Rabbi Yoḥanan. Reish Lakish lets her eat only teruma of rabbinic law; Rabbi Yoḥanan lets her eat even the breast and thigh. First flag: teruma today is of rabbinic law; second: the item is a significant one, normally counted (a round cake of pressed figs). He teaches that such a cake of teruma is nullified among others, which fits only rabbinic teruma. -/
namespace Talmud.BreastAndThighForTheImpotentPriest
open Catalog

def paragraph8 : List String := ["הכי", "נמי", "קאמר", "כשהוא", "מאכילה", "מאכילה", "בתרומה", "בזה\"ז", "דרבנן", "ואין", "מאכילה", "בזמן", "חזה", "ושוק", "ואפילו", "בתרומה", "דרבנן", "דלמא", "אתי", "לאוכלה", "בתרומה", "דאורייתא"]
def paragraph9 : List String := ["ור'", "יוחנן", "אמר", "אף", "מאכילה", "בחזה", "ושוק", "א\"ל", "ר'", "יוחנן", "לר\"ל", "מי", "סברת", "תרומה", "בזה\"ז", "דרבנן", "א\"ל", "אין", "שאני", "שונה", "עיגול", "בעגולים", "עולה"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayEat (biblical yochananView : Bool) : Bool := !biblical || yochananView
abbrev cakeNullified (rabbinicTeruma important : Bool) : Bool := rabbinicTeruma || !important

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 32).take 1 = ["לר\"ל"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 5 = ["ואין", "מאכילה", "בזמן", "חזה", "ושוק"]) ∧
    (mayEat true false = false ∧ mayEat false y = true ∧ mayEat true true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 40).take 5 = ["שאני", "שונה", "עיגול", "בעגולים", "עולה"]) ∧
    (cakeNullified true true = true ∧ cakeNullified false true = false ∧ cakeNullified r false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BreastAndThighForTheImpotentPriest
