import VerifiedTalmud.Catalog
/-! 58a:7–8. Restrict the test to standing on a vessel or another priest’s foot. Model the cited evidence for nesting separately from the question of interposition. -/
namespace Talmud.FeetAndNestedServiceVessels
open Catalog

def paragraph7 : List String := ["תא", "שמע", "היה", "עומד", "על", "גבי", "כלי", "או", "על", "גבי", "רגל", "חבירו", "פסול", "שאני", "רגל", "דלא", "מצי", "מבטיל", "ליה"]
def paragraph8 : List String := ["איכא", "דאמרי", "הכי", "בעי", "מיניה", "דרך", "שירות", "בכך", "או", "אין", "דרך", "שירות", "בכך", "תא", "שמע", "דתנא", "דבי", "רבי", "ישמעאל", "(במדבר", "ד,", "יב)", "את", "כל", "כלי", "השרת", "אשר", "ישרתו", "בם", "בקודש", "שני", "כלים", "ושירות", "אחת"]

def words : List String := paragraph7 ++ paragraph8
abbrev floorContact (onTool onFoot : Bool) := !(onTool || onFoot)
abbrev supportedUse (vessels services : Nat) := vessels = 2 ∧ services = 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 36).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 2).take 11 = ["היה", "עומד", "על", "גבי", "כלי", "או", "על", "גבי", "רגל", "חבירו", "פסול"]) ∧
    (floorContact true x = false ∧ floorContact x true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 34).take 4 = ["דתנא", "דבי", "רבי", "ישמעאל"] ∧
     (words.drop 49).take 4 = ["שני", "כלים", "ושירות", "אחת"]) ∧
    (supportedUse 2 1 ∧ ¬ supportedUse 2 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FeetAndNestedServiceVessels
