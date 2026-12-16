import VerifiedTalmud.Catalog
/-! 2:1:1. Assume the shipment was lost or stolen. The alternative oath is to the townspeople. Assume replacement has already occurred. Both sets retain shekel status. -/
namespace Talmud.LostShekelsAndTheOath
open Catalog

def words : List String := ["משנה:", "מְצָרְפִין", "שְׁקָלִים", "דַּרְכּוֹנוֹת", "מִפְּנֵי", "מַשּׂוֹי", "הַדֶּרֶךְ.", "כְּשֵׁם", "שֶׁהָיוּ", "שׁוֹפָרוֹת", "בַּמִּקְדָּשׁ", "כָּךּ", "הָיוּ", "בַּמְּדִינָה.", "בְּנֵי", "הָעִיר", "שֶׁשִּׁילְחוּ", "אֶת", "שִׁקְלֵיהֶן", "וְנִגְנְבוּ", "אוֹ", "שֶׁאָבְדוּ", "אִם", "נִתְרְמָה", "הַתְּרוּמָה", "נִשְׁבָּעִין", "לַגִּזְבָּרִים", "וְאִם", "לָאו", "נִשְׁבָּעִין", "לִבְנֵי", "הָעִיר", "וּבְנֵי", "הָעִיר", "שׁוֹקְלִין", "תַּחְתֵּיהֶן.", "נִמְצָאוּ", "אוֹ", "שֶׁהֶחֱזִירוּם", "הַגַּנָּבִים", "אֵילּוּ", "וָאֵילּוּ", "שְׁקָלִים", "וְאֵין", "עוֹלִין", "לָהֶן", "לְשָׁנָה", "הַבָּאָה:"]

abbrev oathToTreasurers1192 (drawn : Bool) := drawn
abbrev cityReplaces1192 (drawn : Bool) := !drawn
abbrev nextCredit1192 (_found _returned : Bool) := false

theorem textualCase (d : Bool) :
    ((words.drop 22).take 14 = ["אִם", "נִתְרְמָה", "הַתְּרוּמָה", "נִשְׁבָּעִין", "לַגִּזְבָּרִים", "וְאִם", "לָאו", "נִשְׁבָּעִין", "לִבְנֵי", "הָעִיר", "וּבְנֵי", "הָעִיר", "שׁוֹקְלִין", "תַּחְתֵּיהֶן."]) ∧
    (cityReplaces1192 d = true ↔ oathToTreasurers1192 d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f r : Bool) :
    ((words.drop 36).take 12 = ["נִמְצָאוּ", "אוֹ", "שֶׁהֶחֱזִירוּם", "הַגַּנָּבִים", "אֵילּוּ", "וָאֵילּוּ", "שְׁקָלִים", "וְאֵין", "עוֹלִין", "לָהֶן", "לְשָׁנָה", "הַבָּאָה:"]) ∧
    ((f || r) = true → cityReplaces1192 false = true ∧ nextCredit1192 f r = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

end Talmud.LostShekelsAndTheOath
