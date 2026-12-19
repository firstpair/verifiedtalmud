import VerifiedTalmud.Catalog
/-! 1:4:3. Not. Sacrifice. -/
namespace Talmud.NotBirdsOrMealOfferings
open Catalog

def words : List String := ["אֲבָל", "לֹא", "בָעוֹפוֹת", "וְלֹא", "בַמְּנָחוֹת.", "דִּכְתִיב", "זֶבַח."]

abbrev birds4981 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["אֲבָל", "לֹא", "בָעוֹפוֹת", "וְלֹא", "בַמְּנָחוֹת."]) ∧
    (birds4981 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["דִּכְתִיב", "זֶבַח."]) ∧
    (birds4981 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotBirdsOrMealOfferings
