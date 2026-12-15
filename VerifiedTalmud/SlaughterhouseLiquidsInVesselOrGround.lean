import VerifiedTalmud.Catalog
/-! 17a:19–20. The first flag says the liquid is of the slaughterhouse, the second that it became impure in its place. They are pure only if they became impure there. The first flag says the liquid is of the slaughterhouse, the second that it is in a vessel. Blood and water of the slaughterhouse are pure whether in vessels or on the ground. -/
namespace Talmud.SlaughterhouseLiquidsInVesselOrGround
open Catalog

def paragraph19 : List String := ["והא", "במקומן", "קאמר", "הכי", "קאמר", "לא", "אמרו", "דכן", "אלא", "שנטמאו", "במקומן"]
def paragraph20 : List String := ["תניא", "כוותיה", "דרב", "הדם", "והמים", "משקי", "בית", "מטבחיא", "שנטמאו", "בין", "בכלים", "בין", "בקרקע", "טהורין"]

def words : List String := paragraph19 ++ paragraph20
abbrev pureInPlace (slaughterhouse inPlace : Bool) : Bool := slaughterhouse && inPlace
abbrev pureByRav (slaughterhouse inVessel : Bool) : Bool := slaughterhouse || (inVessel && slaughterhouse)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 13).take 1 = ["דרב"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 5).take 6 = ["לא", "אמרו", "דכן", "אלא", "שנטמאו", "במקומן"]) ∧
    (pureInPlace true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 20).take 5 = ["בין", "בכלים", "בין", "בקרקע", "טהורין"]) ∧
    (pureByRav true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SlaughterhouseLiquidsInVesselOrGround
