import VerifiedTalmud.Catalog
/-! 110a:22. Split the remainder into two equal portions. Count units still under any restriction after the handful alone. Under diffuse weakening every unit remains partly restricted. This comparison leaves Rabbi Yitzhak Nappaha’s dilemma open. -/
namespace Talmud.CorrespondingShareOrGeneralWeakening
open Catalog

def words : List String := ["גמ׳", "בעי", "ר'", "יצחק", "נפחא", "קומץ", "מהו", "שיתיר", "כנגדו", "בשירים", "מישרא", "שרי", "או", "קלושי", "מיקלש"]

abbrev restrictedUnits (localized : Bool) (half : Nat) := if localized then half else half + half

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 2).take 3 = ["ר'", "יצחק", "נפחא"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 1).take 4 = ["בעי", "ר'", "יצחק", "נפחא"] ∧
     (words.drop 5).take 5 = ["קומץ", "מהו", "שיתיר", "כנגדו", "בשירים"]) ∧
    (restrictedUnits true h + h = h + h) := by
  refine ⟨by decide, ?_⟩
  simp [restrictedUnits]

theorem consequence (h : Nat) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 10).take 5 = ["מישרא", "שרי", "או", "קלושי", "מיקלש"]) ∧
    (restrictedUnits true h < restrictedUnits false h ↔ 0 < h) := by
  refine ⟨by decide, ?_⟩
  simp [restrictedUnits]

end Talmud.CorrespondingShareOrGeneralWeakening
