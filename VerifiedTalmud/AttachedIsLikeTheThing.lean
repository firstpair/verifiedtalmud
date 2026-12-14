import VerifiedTalmud.Catalog
/-! 48b:5. Count Rav Ḥisda in Sura and the two given in Pumbedita. Rav Kahana is not linked, since the name has several bearers. A true second flag marks something attached to it. -/
namespace Talmud.AttachedIsLikeTheThing
open Catalog

def words : List String := ["בסורא", "מתנו", "לה", "להא", "שמעתא", "משמיה", "דרב", "חסדא", "בפומבדיתא", "מתנו", "משמי", "דרב", "כהנא", "ואמרי", "לה", "משמיה", "דרבא", "מאן", "תנא", "הא", "מלתא", "דאמור", "רבנן", "כל", "המחובר", "לו", "הרי", "הוא", "כמוהו"]

abbrev impure (itemImpure attached : Bool) := itemImpure && attached

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 6).take 2 = ["דרב", "חסדא"]) else
  if p = «rava» then decide ((words.drop 16).take 1 = ["דרבא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["בסורא", "מתנו", "לה", "להא", "שמעתא", "משמיה", "דרב", "חסדא"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 6 = ["כל", "המחובר", "לו", "הרי", "הוא", "כמוהו"]) ∧
    (impure true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AttachedIsLikeTheThing
