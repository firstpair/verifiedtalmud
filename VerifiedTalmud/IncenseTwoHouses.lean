import VerifiedTalmud.Catalog
/-! 27a:19. The distinction assigns the prohibition on bringing spices in 27a:17 to the mourner’s house. Bar Kappara’s statement about the blessing, quoted at 27a:18, is assigned to the house of the consolers. -/
namespace Talmud.IncenseTwoHouses
open Catalog

def words : List String := ["לא", "קשיא", "הא", "בבית", "האבל", "הא", "בבית", "המנחמין:"]

def context27ap18 : List String := ["איני", "והא", "תני", "בר", "קפרא", "אין", "מברכין", "לא", "על", "המוגמר", "ולא", "על", "הבשמים", "בבית", "האבל", "ברוכי", "הוא", "דלא", "מברכין", "הא", "אתויי", "מייתי'"]
inductive House where
  | mourner | consolers
  deriving DecidableEq
inductive Restriction where
  | bringing | blessing
  deriving DecidableEq
def restriction : House → Restriction
  | .mourner => .bringing
  | .consolers => .blessing
def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((context27ap18.drop 3).take 2 = ["בר", "קפרא"]) else
  false

theorem textualCase  :
    (inPassage «bar-kappara» = true ∧
     (words.drop 2).take 3 = ["הא", "בבית", "האבל"]) ∧
    (restriction .mourner = .bringing) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : House) :
    (inPassage «bar-kappara» = true ∧
     (words.drop 5).take 3 = ["הא", "בבית", "המנחמין:"]) ∧
    (restriction h = .blessing ↔ h = .consolers) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.IncenseTwoHouses
