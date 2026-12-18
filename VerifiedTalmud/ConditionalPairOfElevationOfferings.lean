import VerifiedTalmud.Catalog
/-! 8:2:3. Follow the aligned English assignment of the two alternatives in the Hebrew. Mark the obligatory offering true and the voluntary one false. The second comes after the thirty-day count. A doubtful purification offering corresponds to the originally pure branch. Test whether the first elevation offering identifies that branch. -/
namespace Talmud.ConditionalPairOfElevationOfferings
open Catalog

def words : List String := ["כֵּיצַד", "עוֹשִׂין", "לוֹ", "לְהַחֲמִיר.", "מֵבִיא", "שְׁתֵּי", "צִיפּוֹרֵי", "דְּרוֹר.", "שׁוֹחֵט", "אֶחָד", "מֵהֶן", "עַל", "כְּלִי", "חֶרֶשׂ", "עַל", "מַיִם", "חַיִים.", "חוֹפֵר", "וְקוֹבְרָהּ", "בְּפָנָיו", "וָאֲסוּרָה", "בַהֲנָיָיה.", "וְגִילַּח", "רֹאשׁוֹ", "וּזְקָנוֹ", "וְגַבּוֹת", "עֵינָיו", "כְּדֶרֶךְ", "שֶׁמְצוֹרָעִין", "מְגַלְּחִין", "אוֹתָהּ.", "וּמוֹנִין", "שְׁלֹשִׁים", "יוֹם", "וּמֵבִיא", "עוֹלַת", "בְּהֵמָה", "אֲחֶרֶת", "וּמַתְנֶה", "עָלֶיהָ", "וְאוֹמֵר.", "אִם", "טָמֵא", "הָיִיתִי", "הָעוֹלָה", "הָרִאשׁוֹנָה", "נְדָבָה", "אוֹ", "חוֹבָה", "וְהַחַטָּאת", "מֵחוֹבָתִי.", "וְאִם", "טָהוֹר", "הָיִיתִי", "הָעוֹלָה", "הָרִאשׁוֹנָה", "חוֹבָה", "אוֹ", "נְדָבָה", "וְהַחַטָּאת", "סָפֵק.", "מְגַלֵּחַ", "רֹאשׁוֹ", "וּזְקָנוֹ", "וְגַבּוֹת", "עֵינָיו", "כְּדֶרֶךְ", "שֶׁמְצוֹרָע", "מְגַלֵּחַ."]

abbrev duties1803 (impure : Bool) := (!impure,impure)
abbrev required1803 (impure second : Bool) := if second then (duties1803 impure).2 else (duties1803 impure).1

theorem textualCase (i : Bool) :
    ((words.drop 31).take 7 = ["וּמוֹנִין", "שְׁלֹשִׁים", "יוֹם", "וּמֵבִיא", "עוֹלַת", "בְּהֵמָה", "אֲחֶרֶת"] ∧
     (words.drop 41).take 8 = ["אִם", "טָמֵא", "הָיִיתִי", "הָעוֹלָה", "הָרִאשׁוֹנָה", "נְדָבָה", "אוֹ", "חוֹבָה"] ∧
     (words.drop 51).take 8 = ["וְאִם", "טָהוֹר", "הָיִיתִי", "הָעוֹלָה", "הָרִאשׁוֹנָה", "חוֹבָה", "אוֹ", "נְדָבָה"]) ∧
    (required1803 i true ≠ required1803 i false ∧ (required1803 i true || required1803 i false) = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 49).take 2 = ["וְהַחַטָּאת", "מֵחוֹבָתִי."] ∧
     (words.drop 59).take 2 = ["וְהַחַטָּאת", "סָפֵק."]) ∧
    (required1803 i false = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ConditionalPairOfElevationOfferings
