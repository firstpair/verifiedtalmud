import VerifiedTalmud.Catalog
/-! 18:1:4. Clear refers to disturbing the store as in the opening question. Enter and leave mean making the stated path for those purposes. Hold the limited path constant. The text expressly includes movement in either direction. -/
namespace Talmud.AccessWithoutClearingTheStorehouse
open Catalog

def words : List String := ["מָהוּ", "לְפַנּוֹת", "מִן", "הָאוֹצָר", "כְּסֶדֶר", "הַזֶּה.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "וְשָׁוִין", "שֶׁלֹּא", "יִגַּע", "בָּאוֹצָר.", "אֲבָל", "עוֹשֶׂה", "הוּא", "שְׁבִיל", "וְנִכְנַס", "וְיוֹצֵא."]

inductive Action1188 where
  | clear | enter | leave
  deriving DecidableEq
open Action1188
def allowed1188 : Action1188 → Bool
  | clear => false
  | enter | leave => true

theorem textualCase (a : Action1188) :
    ((words.drop 9).take 10 = ["וְשָׁוִין", "שֶׁלֹּא", "יִגַּע", "בָּאוֹצָר.", "אֲבָל", "עוֹשֶׂה", "הוּא", "שְׁבִיל", "וְנִכְנַס", "וְיוֹצֵא."]) ∧
    (allowed1188 a = true ↔ a = enter ∨ a = leave) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 13).take 6 = ["אֲבָל", "עוֹשֶׂה", "הוּא", "שְׁבִיל", "וְנִכְנַס", "וְיוֹצֵא."]) ∧
    (allowed1188 enter = allowed1188 leave ∧ allowed1188 enter ≠ allowed1188 clear) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AccessWithoutClearingTheStorehouse
