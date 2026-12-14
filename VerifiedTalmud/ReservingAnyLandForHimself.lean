import VerifiedTalmud.Catalog
/-! 3:7:9. The first flag marks that he reserved some land for himself, the second that he recovered. If he reserved any land, the gift stands whether or not he recovered. The flags are as above. If he reserved no land the gift is void, but only if he recovered; if he died it stands. -/
namespace Talmud.ReservingAnyLandForHimself
open Catalog

def words : List String := ["שִׁיֵיר", "קַרְקַע", "כָּל", "שֶׁהוּא", "מַתָּנָתוֹ", "קַיֶימֶת", "וַאֲפִילוּ", "לֹא", "הִבְרִיא.", "לֹא", "שִׁיֵיר", "קַרְקַע", "כָּל", "שֶׁהוּא", "אֵין", "מַתָּנָתוֹ", "קַיֶימֶת", "וְהוּא", "שֶׁהִבְרִיא."]

abbrev giftStands (reservedLand recovered : Bool) := reservedLand || !recovered

theorem textualCase (r : Bool) :
    ((words.drop 0).take 9 = ["שִׁיֵיר", "קַרְקַע", "כָּל", "שֶׁהוּא", "מַתָּנָתוֹ", "קַיֶימֶת", "וַאֲפִילוּ", "לֹא", "הִבְרִיא."]) ∧
    (giftStands true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 9).take 10 = ["לֹא", "שִׁיֵיר", "קַרְקַע", "כָּל", "שֶׁהוּא", "אֵין", "מַתָּנָתוֹ", "קַיֶימֶת", "וְהוּא", "שֶׁהִבְרִיא."]) ∧
    (giftStands false true = false ∧ giftStands false false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReservingAnyLandForHimself
