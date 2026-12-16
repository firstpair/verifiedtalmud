import VerifiedTalmud.Catalog
/-! 3:1:10. The just are shown their reward in this world. Satisfaction intervenes between seeing it and sleeping. The sequence describes the reported events. Map seeing the pictured menu to seeing the reward. The two remaining stages correspond in order, with no eating stage inserted between seeing and satisfaction. -/
namespace Talmud.TheGuestsAndThePictureOfTheFeast
open Catalog

def words : List String := ["הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "מַרְאֶה", "לָהן", "לַצַּדִּיקִים", "מַתָּן", "שְׂכָרָן", "בְּעוֹלָם", "הַזֶּה", "וְנַפְשָׁם", "שְׂבֵיעָה", "וְהֵן", "יְשֵׁינִין", "לָהֶן.", "לַמֶּלֶךְ", "שֶׁעָשָׂה", "סְעוּדָה", "וְצָר", "כָּל", "מִינֵי", "סְעוּדָה", "בְמַפָּה.", "כֵּיוָן", "שֶׁנִּכְנְסוּ", "הָאוֹרְחִין", "רָאוּ", "אוֹתָן", "וְנַפְשָׁם", "שְׂבֵיעָה", "וְיִשְׁנוּ", "לָהֶן."]

inductive Scene991 where
  | glimpse | satisfied | sleep
  deriving DecidableEq
open Scene991
abbrev reward991 := [glimpse, satisfied, sleep]
abbrev dinner991 := [glimpse, satisfied, sleep]

theorem textualCase  :
    ((words.drop 3).take 12 = ["מַרְאֶה", "לָהן", "לַצַּדִּיקִים", "מַתָּן", "שְׂכָרָן", "בְּעוֹלָם", "הַזֶּה", "וְנַפְשָׁם", "שְׂבֵיעָה", "וְהֵן", "יְשֵׁינִין", "לָהֶן."]) ∧
    (reward991[0]? = some glimpse ∧ reward991[1]? = some satisfied ∧ reward991[2]? = some sleep) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 5 = ["וְצָר", "כָּל", "מִינֵי", "סְעוּדָה", "בְמַפָּה."] ∧
     (words.drop 26).take 6 = ["רָאוּ", "אוֹתָן", "וְנַפְשָׁם", "שְׂבֵיעָה", "וְיִשְׁנוּ", "לָהֶן."]) ∧
    (dinner991.tail = reward991.tail ∧ dinner991.take 2 = [glimpse, satisfied] ∧ dinner991.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheGuestsAndThePictureOfTheFeast
