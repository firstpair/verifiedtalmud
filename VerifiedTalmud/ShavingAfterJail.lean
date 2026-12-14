import VerifiedTalmud.Catalog
/-! 3:1:4. The first flag says he has been released from jail; the second that he was held by Gentiles. The first thought limited the permission to Gentile jails. The conclusion extends the permission even to one held by Jews, since nobody wants to groom in jail; only his release matters. -/
namespace Talmud.ShavingAfterJail
open Catalog

def words : List String := ["וְהַיּוֹצֵא", "מִבֵּית", "הָאֲסוּרִין.", "הֲוִינָן", "סָבְרִין", "מֵימַר.", "בְּשֶׁהָיָה", "חָבוּשׁ", "אֶצֶל", "הַגּוֹיִם.", "אֲבָל", "אִם", "הָיָה", "חָבוּשׁ", "אֶצֶל", "יִשְׂרָאֵל", "לֹא.", "אֲתַא", "מֵימַר", "לָךְ.", "וַאֲפִילוּ", "חָבוּשׁ", "אֶצֶל", "יִשְׂרָאֵל.", "אֵינוֹ", "עָרֶב", "לָאָדָם", "לְגַלֵּחַ", "בְּבֵית", "הָאֲסוּרִין."]

abbrev firstThought (released jailedByGentiles : Bool) : Bool := released && jailedByGentiles
abbrev mayShave (released jailedByGentiles : Bool) : Bool := released

theorem textualCase (r : Bool) :
    ((words.drop 6).take 4 = ["בְּשֶׁהָיָה", "חָבוּשׁ", "אֶצֶל", "הַגּוֹיִם."]) ∧
    (firstThought r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r g : Bool) :
    ((words.drop 20).take 4 = ["וַאֲפִילוּ", "חָבוּשׁ", "אֶצֶל", "יִשְׂרָאֵל."]) ∧
    (mayShave r g = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases g <;> decide

end Talmud.ShavingAfterJail
