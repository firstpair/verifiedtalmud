import VerifiedTalmud.Catalog
/-! 11b:4. The flags mark an animal lacking a limb on which its life depends, one lacking another limb (here the consecrated leg), and a vow to bring a burnt offering with the limbs on which its life depends. An ordinary vow is not fulfilled with an animal that lacks a limb. The flags are as above. Rava: it is sold to one who vowed a burnt offering with its vital limbs; the consecrated leg is not vital, so the animal fulfills his vow. An animal lacking a vital limb never does. -/
namespace Talmud.LegConsecratedBurntOfferingSold
open Catalog

def words : List String := ["אמר", "מר", "תמכר", "לצרכי", "עולות", "והא", "קמייתי", "בהמה", "מחוסרת", "אבר", "אמר", "רבא", "באומר", "הרי", "עלי", "עולה", "בחייה"]

abbrev fulfills (lacksLifeLimb lacksOtherLimb vowedLifeLimbs : Bool) := !lacksLifeLimb && (!lacksOtherLimb || vowedLifeLimbs)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 3 = ["אמר", "רבא", "באומר"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["תמכר", "לצרכי", "עולות", "והא", "קמייתי", "בהמה", "מחוסרת", "אבר"]) ∧
    (fulfills false true false = false ∧ fulfills false false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (o v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 5 = ["באומר", "הרי", "עלי", "עולה", "בחייה"]) ∧
    (fulfills false true true = true ∧ fulfills true o v = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases v <;> decide

end Talmud.LegConsecratedBurntOfferingSold
