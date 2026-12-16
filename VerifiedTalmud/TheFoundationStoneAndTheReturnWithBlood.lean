import VerifiedTalmud.Catalog
/-! 53b:10. The aligned edition identifies the early prophets collectively as David and Samuel. The Hebrew gives no individual names. The foundation stone supplies the surface, three fingerbreadths above the local floor. After taking the stirred blood, the priest returned. Record upward as true and downward as false. There are eight applications, with the only upward one first. -/
namespace Talmud.TheFoundationStoneAndTheReturnWithBlood
open Catalog

def words : List String := ["מתני׳", "משניטל", "ארון", "אבן", "היתה", "שם", "מימות", "נביאים", "ראשונים", "ושתייה", "היתה", "נקראת", "גבוה", "מן", "הארץ", "שלש", "אצבעות", "ועליה", "היה", "נותן", "נטל", "את", "הדם", "ממי", "שהיה", "ממרס", "בו", "נכנס", "למקום", "שנכנס", "ועמד", "במקום", "שעמד", "והזה", "ממנו", "אחת", "למעלה", "ושבע", "למטה"]

abbrev aboveFloor966 (floor : Nat) := floor + 3
abbrev sprinkles966 := [true] ++ List.replicate 7 false

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 7).take 1 = ["נביאים"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 8).take 1 = ["ראשונים"]) else
  false

theorem textualCase (f h : Nat) :
    (inPassage «king-david» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 3).take 6 = ["אבן", "היתה", "שם", "מימות", "נביאים", "ראשונים"] ∧
     (words.drop 12).take 8 = ["גבוה", "מן", "הארץ", "שלש", "אצבעות", "ועליה", "היה", "נותן"]) ∧
    (aboveFloor966 f = h ↔ f ≤ h ∧ h - f = 3) := by
  refine ⟨by decide, ?_⟩
  unfold aboveFloor966
  omega

theorem consequence  :
    (inPassage «king-david» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 27).take 6 = ["נכנס", "למקום", "שנכנס", "ועמד", "במקום", "שעמד"] ∧
     (words.drop 35).take 4 = ["אחת", "למעלה", "ושבע", "למטה"]) ∧
    (sprinkles966.length = 8 ∧ sprinkles966.head? = some true ∧ (sprinkles966.filter id).length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFoundationStoneAndTheReturnWithBlood
