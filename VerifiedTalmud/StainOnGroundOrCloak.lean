import VerifiedTalmud.Catalog
/-! 58a:3–4. A cloak cannot be examined well, so a stain on it may have come from elsewhere; the first flag marks an examination, the second that the surface is the ground. Rav Yirmeya is not named because the catalog has several entries of that name. Even on the ground, which can be examined well, the stain is pure once she examined it. -/
namespace Talmud.StainOnGroundOrCloak
open Catalog

def paragraph3 : List String := ["בשלמא", "לרב", "אשי", "היינו", "דקאמר", "קרקע", "אלא", "לרב", "ירמיה", "מאי", "איריא", "קרקע", "אפילו", "גלימא", "נמי", "לא", "מיבעיא", "קאמר"]
def paragraph4 : List String := ["לא", "מיבעיא", "גלימא", "דלא", "מבדק", "שפיר", "ואיכא", "למימר", "מעלמא", "אתא", "אלא", "אפילו", "קרקע", "דמבדק", "שפיר", "דאיכא", "למימר", "מגופה", "אתיא", "טהור"]

def words : List String := paragraph3 ++ paragraph4
abbrev pureAfterCheck (examined onGround : Bool) := examined || !onGround

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 3 = ["אשי", "היינו", "דקאמר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 6 = ["בשלמא", "לרב", "אשי", "היינו", "דקאמר", "קרקע"]) ∧
    (pureAfterCheck e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 28).take 5 = ["אלא", "אפילו", "קרקע", "דמבדק", "שפיר"]) ∧
    (pureAfterCheck true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.StainOnGroundOrCloak
