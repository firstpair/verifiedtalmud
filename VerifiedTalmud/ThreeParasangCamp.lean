import VerifiedTalmud.Catalog
/-! 55b:15. Multiply the two sides of three parasangs, as Rabba bar bar Ḥana reports in Rabbi Yoḥanan’s name. Assume four mil to the parasang, a conversion not stated in this paragraph. -/
namespace Talmud.ThreeParasangCamp
open Catalog

def words : List String := ["מתיב", "רב", "חסדא", "(במדבר", "לג,", "מט)", "ויחנו", "על", "הירדן", "מבית", "הישימות", "ואמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "לדידי", "חזי", "לי", "ההוא", "אתרא", "והוי", "תלתא", "פרסי", "על", "תלתא", "פרסי"]

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "חסדא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 12).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 1 = ["יוחנן"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 5 = ["תלתא", "פרסי", "על", "תלתא", "פרסי"]) ∧
    (s = 3 → s * 3 = 9) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 5 = ["לדידי", "חזי", "לי", "ההוא", "אתרא"]) ∧
    (p = 3 → 4 * p = 12) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeParasangCamp
