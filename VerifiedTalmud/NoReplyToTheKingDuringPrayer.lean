import VerifiedTalmud.Catalog
/-! 5:1:1. The first flag marks one in prayer, the second the king’s greeting; outside prayer one would answer. The second flag marks the snake; while praying he does not stop. -/
namespace Talmud.NoReplyToTheKingDuringPrayer
open Catalog

def words : List String := ["משנה:", "אֵין", "עוֹמְדִין", "לְהִתְפַּלֵּל", "אֶלָּא", "מִתּוֹךְ", "כּוֹבֶד", "רֹאשּׁ.", "חֲסִידִים", "הָרִאשׁוֹנִים", "הָיוּ", "שׁוֹהִין", "שָׁעָה", "אַחַת", "וּמִתְפַּלְלִין", "כְּדֵי", "שֶׁיְּכַוְּנוּ", "אֶת", "לִבָּם.", "אֲפִילוּ", "הַמֶּלֶךְ", "שׁוֹאֵל", "בִּשְׁלוֹמוֹ", "לֹא", "יְשִׁיבֶנּוּ.", "וַאֲפִילוּ", "נָחָשׁ", "כָּרוּךְ", "עַל", "עֲקֵבוֹ", "לֹא", "יַפְסִיק."]

abbrev answersGreeting (praying kingAsks : Bool) := kingAsks && !praying
abbrev interrupts (praying snakeOnHeel : Bool) := snakeOnHeel && !praying

theorem textualCase (k : Bool) :
    ((words.drop 19).take 6 = ["אֲפִילוּ", "הַמֶּלֶךְ", "שׁוֹאֵל", "בִּשְׁלוֹמוֹ", "לֹא", "יְשִׁיבֶנּוּ."]) ∧
    (answersGreeting true k = false ∧ answersGreeting false true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (s : Bool) :
    ((words.drop 25).take 7 = ["וַאֲפִילוּ", "נָחָשׁ", "כָּרוּךְ", "עַל", "עֲקֵבוֹ", "לֹא", "יַפְסִיק."]) ∧
    (interrupts true s = false ∧ interrupts false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NoReplyToTheKingDuringPrayer
