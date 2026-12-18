import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WholeCommandment
open Catalog

/- SOURCE: Horayot 4a:10.
MODELING: Nahman bar Yitzhak’s singular reading compares a partial annulment within one commandment with partiality across two. Assume positive sizes. -/

def single (p : Person) (portion : Nat) (size : Nat) := p=«rav-nahman-b-yitzhak» ∧ 0<portion ∧ portion<size

def plural (portion : Nat) (size : Nat) (second : Nat) := 0<portion ∧ portion<size+second

def attribution10 : List String := ["חזקיה", "אמר", "אמר", "קרא", "(ויקרא", "ד,", "יג)", "ועשו", "אחת", "מכל", "מצות", "מכל", "מצות", "ולא", "כל", "מצות", "מצות", "תרתי", "משמע", "אמר", "ר\"נ", "בר", "יצחק", "מצות", "כתי'"]

def participant (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((attribution10.drop 0).take 2 = ["חזקיה", "אמר"]) else
  false

theorem wholeCase (size : Nat) (second : Nat) : (participant «hizkiyah-b-hiyya» = true) ∧
    (0<size → 0<second → plural size size second ∧ ¬single «rav-nahman-b-yitzhak» size size) := by
  refine ⟨by decide, ?_⟩
  unfold single plural at *
  grind

theorem agreementBelowBoundary (portion : Nat) (size : Nat) (second : Nat) : (participant «hizkiyah-b-hiyya» = true) ∧
    (single «rav-nahman-b-yitzhak» portion size → plural portion size second) := by
  refine ⟨by decide, ?_⟩
  unfold single plural at *
  grind

end Talmud.WholeCommandment
