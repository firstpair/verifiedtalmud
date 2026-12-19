import VerifiedTalmud.Catalog
/-! 27b:13. Take two identical oaths and one completed violation. Whether the first alone has been dissolved in time or both stand, the effective claims sum to one. An inactive oath persists. If the first is released the second supplies the liability, unlike a model discarding the second outright. -/
namespace Talmud.TwoOathsOnTheSameLoaf
open Catalog

def words : List String := ["שבועה", "שלא", "אוכלנה", "ואכלה", "אינו", "חייב", "אלא", "אחת", "כו':", "הא", "תו", "למה", "לי"]

def context27bp15 : List String := ["למאי", "הלכתא", "לכדרבא", "דאמר", "רבא", "שאם", "נשאל", "על", "הראשונה", "עלתה", "לו", "שניה", "תחתיה"]
def context27bp14 : List String := ["הא", "קמ\"ל", "חיובא", "הוא", "דליכא", "הא", "שבועה", "איכא", "דאי", "משכחת", "רווחא", "חיילא"]
def first (released : Bool) : Nat := if released then 0 else 1
def second (released : Bool) : Nat := if released then 1 else 0
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context27bp15.drop 3).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (r : Bool) :
    ((words.drop 0).take 8 = ["שבועה", "שלא", "אוכלנה", "ואכלה", "אינו", "חייב", "אלא", "אחת"]) ∧
    (((context27bp14.drop 2).take 6 = ["חיובא", "הוא", "דליכא", "הא", "שבועה", "איכא"]) ∧ (first r + second r = 1 ∧ first r ≠ second r)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 4 = ["הא", "תו", "למה", "לי"]) ∧
    (((context27bp14.drop 2).take 6 = ["חיובא", "הוא", "דליכא", "הא", "שבועה", "איכא"] ∧ (context27bp15.drop 5).take 8 = ["שאם", "נשאל", "על", "הראשונה", "עלתה", "לו", "שניה", "תחתיה"]) ∧ (first r + second r ≠ first r ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoOathsOnTheSameLoaf
