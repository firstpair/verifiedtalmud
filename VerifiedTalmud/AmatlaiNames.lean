import VerifiedTalmud.Catalog
/-! Bava Batra 91a:14. SOURCE: two identical given names, two
different patronymics. Parse two checked spans literally. MODEL:
within this report only. The wordplay is a memory aid, not evidence
of historicity or an assertion about the named women. -/
namespace Talmud.AmatlaiNames
open Catalog

def firstName : List String := ["אמתלאי", "בת", "כרנבו"]
def secondName : List String := ["אמתלאי", "בת", "עורבתי"]

def identify : List String → Option Person
  | ["אמתלאי","בת","כרנבו"] => some «amatlai-daughter-of-karnevo»
  | ["אמתלאי","בת","עורבתי"] => some «amatlai-daughter-of-orevati»
  | _ => none

def record (via speaker child : Person) (ws : List String) :=
  via=«rav-hanan-b-rabbah» ∧ speaker=«rav» ∧ ((child=«abraham» ∧ ws=firstName) ∨ (child=«haman» ∧ ws=secondName))

theorem openingWords :
    firstName.take 2 = secondName.take 2 ∧
    identify firstName = some «amatlai-daughter-of-karnevo» ∧ identify secondName = some «amatlai-daughter-of-orevati» ∧
    identify (firstName.take 2) = none := by decide

theorem two (child : Person) (ws : List String) (h : record «rav-hanan-b-rabbah» «rav» child ws) :
    (child=«abraham» ∧ identify ws=some «amatlai-daughter-of-karnevo») ∨ (child=«haman» ∧ identify ws=some «amatlai-daughter-of-orevati») := by
  rcases h.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,openingWords.2.1⟩
  · exact Or.inr ⟨rfl,openingWords.2.2.1⟩

theorem recover (x y : Person) (a b : List String)
    (h : record «rav-hanan-b-rabbah» «rav» x a) (k : record «rav-hanan-b-rabbah» «rav» y b) :
    identify a = identify b ↔ x=y := by
  rcases h.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases k.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem suffix (x y : Person) (a b : List String)
    (h : record «rav-hanan-b-rabbah» «rav» x a) (k : record «rav-hanan-b-rabbah» «rav» y b) :
    a.drop 2 = b.drop 2 ↔ x=y := by
  rcases h.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases k.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem impossible :
    ¬ ∃ lookup : List String → Person,
      lookup (firstName.take 2) = «amatlai-daughter-of-karnevo» ∧ lookup (secondName.take 2) = «amatlai-daughter-of-orevati» := by
  rintro ⟨f,h,k⟩
  have ne : «amatlai-daughter-of-karnevo» ≠ «amatlai-daughter-of-orevati» := by decide
  exact ne (h.symm.trans ((congrArg f openingWords.1).trans k))

theorem patronymics {α : Type} (ref : Person → α) (father : α → α)
    (k o : α) (d : k ≠ o)
    (a : father (ref «amatlai-daughter-of-karnevo») = k) (b : father (ref «amatlai-daughter-of-orevati») = o) :
    ref «amatlai-daughter-of-karnevo» ≠ ref «amatlai-daughter-of-orevati» := by
  exact fun h => d (a.symm.trans ((congrArg father h).trans b))

end Talmud.AmatlaiNames
