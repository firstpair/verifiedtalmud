import VerifiedTalmud.Catalog
/-! 32a:11–12. Tefillin are written on klaf and a mezuza on dokhsostos, as the preferred way. The first flag marks tefillin, the second klaf. In tefillin a switch is unfit. -/
namespace Talmud.ParchmentForTefillinDuchsustosForMezuza
open Catalog

def paragraph11 : List String := ["הא", "מורידין", "עושין", "והתניא", "הלכה", "למשה", "מסיני", "תפילין", "על", "הקלף", "ומזוזה", "על", "דוכסוסטוס", "קלף", "במקום", "בשר", "דוכסוסטוס", "במקום", "שער", "למצוה"]
def paragraph12 : List String := ["והתניא", "שינה", "פסול", "בתפילין", "והתניא", "שינה", "בין", "בזה", "ובין", "בזה", "פסול", "אידי", "ואידי", "בתפילין", "והא", "דכתבינהו", "אקלף", "במקום", "שער", "והא"]

def words : List String := paragraph11 ++ paragraph12
abbrev correctMaterial (tefillin klaf : Bool) : Bool := tefillin == klaf

theorem textualCase  :
    ((words.drop 7).take 6 = ["תפילין", "על", "הקלף", "ומזוזה", "על", "דוכסוסטוס"]) ∧
    (correctMaterial true true = true ∧ correctMaterial false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 21).take 3 = ["שינה", "פסול", "בתפילין"]) ∧
    (correctMaterial true false = false ∧ correctMaterial t t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ParchmentForTefillinDuchsustosForMezuza
