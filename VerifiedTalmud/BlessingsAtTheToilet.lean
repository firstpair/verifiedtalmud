import VerifiedTalmud.Catalog
/-! 9:4:3. Two, entering and leaving. Who formed man with wisdom. -/
namespace Talmud.BlessingsAtTheToilet
open Catalog

def words : List String := ["נִכְנַס", "לְבֵית", "הַכִּסֵּא", "מְבָרֵךְ", "שְׁתַּיִם", "אַחַת", "בִּכְנִיסָתוֹ", "וְאַחַת", "בִּיצִיאָתוֹ.", "בִּכְנִיסָתוֹ", "מַהוּ", "אוֹמֵר", "כָּבוֹד", "לָכֶם", "הַמְּכוּבָּדִים", "מְשָׁרְתֵי", "קוֹדֶשׁ", "דֶּרֶךְ", "אֶרֶץ", "הוּא", "פַּנּוּ", "דֶּרֶךְ", "בָּרוּךְ", "הָאֵל", "הַכָּבוֹד.", "כְּשֶׁהוּא", "יוֹצֵא", "מַהוּ", "אוֹמֵר", "בָּרוּךְ", "אֲשֶׁר", "יָצַר", "אֶת", "הָאָדָם", "בְּחָכְמָה."]

abbrev blessings2807 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 9 = ["נִכְנַס", "לְבֵית", "הַכִּסֵּא", "מְבָרֵךְ", "שְׁתַּיִם", "אַחַת", "בִּכְנִיסָתוֹ", "וְאַחַת", "בִּיצִיאָתוֹ."]) ∧
    (blessings2807 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 6 = ["בָּרוּךְ", "אֲשֶׁר", "יָצַר", "אֶת", "הָאָדָם", "בְּחָכְמָה."]) ∧
    (blessings2807 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlessingsAtTheToilet
