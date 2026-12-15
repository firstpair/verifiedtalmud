import VerifiedTalmud.Catalog
/-! 54a:14–15. Use a fixed minimum volume and count equality as sufficient. Compare the gain with shrinkage in reverse. Do not assign the same legal source to both directions. -/
namespace Talmud.ChangingVolumeAndTheSourceOfImpurity
open Catalog

def paragraph14 : List String := ["ת\"ש", "בשר", "זקנה", "שהיה", "בו", "כשיעור", "וצמק", "פחות", "מכשיעור", "טמא", "לשעבר", "וטהור", "מיכן", "ולהבא"]
def paragraph15 : List String := ["אמר", "רבה", "כל", "היכא", "דמעיקרא", "הוה", "ביה", "והשתא", "לית", "ביה", "הא", "לית", "ביה", "וכל", "היכא", "דמעיקרא", "לא", "הוה", "ביה", "והשתא", "הוה", "ביה", "מדרבנן"]

def words : List String := paragraph14 ++ paragraph15
abbrev lostMeasure (before now limit : Nat) := limit ≤ before ∧ now < limit
abbrev rabbinicGain (before now limit : Nat) := before < limit ∧ limit ≤ now

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 15).take 1 = ["רבה"]) else
  false

theorem textualCase (a b k : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 3).take 11 = ["שהיה", "בו", "כשיעור", "וצמק", "פחות", "מכשיעור", "טמא", "לשעבר", "וטהור", "מיכן", "ולהבא"]) ∧
    (lostMeasure (k+a) (k+a-b) k ↔ 0 < k ∧ a < b) := by
  refine ⟨by decide, ?_⟩
  unfold lostMeasure
  omega

theorem consequence (a b k : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 14).take 2 = ["אמר", "רבה"] ∧
     (words.drop 27).take 10 = ["וכל", "היכא", "דמעיקרא", "לא", "הוה", "ביה", "והשתא", "הוה", "ביה", "מדרבנן"]) ∧
    ((rabbinicGain a b k ↔ lostMeasure b a k) ∧ (rabbinicGain a b k → a < b)) := by
  refine ⟨by decide, ?_⟩
  unfold rabbinicGain lostMeasure
  omega

end Talmud.ChangingVolumeAndTheSourceOfImpurity
