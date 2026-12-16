import VerifiedTalmud.Catalog
/-! 40b:3–5. Assume the partial admission triggers the movable oath. Without that trigger the extension cannot arise, as in the proposed exemption for separate classes. Shevuot is the principal discussion. The incidental formulation starts with property under dispute and asks whether a movable oath binds it. Reversing the order of the tests preserves the rule. -/
namespace Talmud.LandDrawnIntoTheVesselOath
open Catalog

def paragraph3 : List String := ["הוא", "הדין", "דאפי'", "כלים", "וכלים", "נמי", "פטור", "והא", "דקתני", "כלים", "וקרקעות", "קמ\"ל", "דכי", "הודה", "במקצת", "כלים", "חייב", "אף", "על", "הקרקעות"]
def paragraph4 : List String := ["מאי", "קמ\"ל", "זוקקין", "תנינא", "זוקקין", "את", "הנכסים", "שיש", "להן", "אחריות", "לישבע", "עליהן"]
def paragraph5 : List String := ["הא", "עיקר", "ההיא", "אגב", "גררא", "נסבה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev extended158 (movableOath landClaim : Bool) := movableOath && landClaim

theorem textualCase (land : Bool) :
    ((words.drop 3).take 4 = ["כלים", "וכלים", "נמי", "פטור"] ∧
     (words.drop 13).take 7 = ["הודה", "במקצת", "כלים", "חייב", "אף", "על", "הקרקעות"]) ∧
    (extended158 true land = land ∧ extended158 false land = false) := by
  refine ⟨by decide, ?_⟩
  cases land <;> decide

theorem consequence (o l : Bool) :
    ((words.drop 24).take 8 = ["זוקקין", "את", "הנכסים", "שיש", "להן", "אחריות", "לישבע", "עליהן"] ∧
     (words.drop 32).take 6 = ["הא", "עיקר", "ההיא", "אגב", "גררא", "נסבה"]) ∧
    (extended158 o l = (l && o)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases l <;> decide

end Talmud.LandDrawnIntoTheVesselOath
