import VerifiedTalmud.Catalog
/-! 9:8:2. How. Only with oath. -/
namespace Talmud.NotInHisPresenceOath
open Catalog

def words : List String := ["הלכה:", "הַפּוֹגֶמֶת", "כְּתוּבָּתָהּ", "כֵּיצַד.", "הָיְתָה", "כְתוּבָּתָהּ", "אֶלֶף", "זוּז", "כול׳.", "וְעֵד", "אֶחָד", "מֵעִידָהּ", "שֶׁהִיא", "פְרוּעָה", "כול׳.", "כֵּינִי", "מַתְנִיתָא.", "וְשֶׁלֹּא", "בְּפָנָיו", "לֹא", "תִיפָּרַע", "אֶלָּא", "בִשְׁבוּעָה."]

abbrev oath4555 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 3 = ["הַפּוֹגֶמֶת", "כְּתוּבָּתָהּ", "כֵּיצַד."]) ∧
    (oath4555 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 6 = ["וְשֶׁלֹּא", "בְּפָנָיו", "לֹא", "תִיפָּרַע", "אֶלָּא", "בִשְׁבוּעָה."]) ∧
    (oath4555 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotInHisPresenceOath
