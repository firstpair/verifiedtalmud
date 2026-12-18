import VerifiedTalmud.Catalog
/-! 1:6:5. The flag says whether the Temple acquires. By money, anywhere. -/
namespace Talmud.HeavenAcquiresByMoney
open Catalog

def words : List String := ["מַתְנִיתָא.", "רְשׁוּת", "הַגָּבוֹהַּ", "בְּכֶסֶף", "וּרְשׁוּת", "הַהֶדְיוֹט", "בַּחֲזָקָה.", "כֵּיצַד.", "גִּיזְבַּר", "שֶׁנָּתַן", "מָעוֹת", "הֶקְדֵּשׁ", "בִּמְטַלְטְלַין", "קָנָה", "הֶקְדֵּשׁ", "בְּכָל", "מָקוֹם", "שֶׁהוּא.", "שֶׁנֶּאֱמַר", "לַיי", "הָאָרֶץ", "וּמְלוֹאָהּ", "תֵּבֵל", "וְיוֹשְׁבֵי", "בָהּ."]

abbrev acquires2594 (temple : Bool) : String := if temple then "money" else "taking hold"

theorem textualCase  :
    ((words.drop 1).take 6 = ["רְשׁוּת", "הַגָּבוֹהַּ", "בְּכֶסֶף", "וּרְשׁוּת", "הַהֶדְיוֹט", "בַּחֲזָקָה."]) ∧
    (acquires2594 true = "money" ∧ acquires2594 false = "taking hold") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 10 = ["גִּיזְבַּר", "שֶׁנָּתַן", "מָעוֹת", "הֶקְדֵּשׁ", "בִּמְטַלְטְלַין", "קָנָה", "הֶקְדֵּשׁ", "בְּכָל", "מָקוֹם", "שֶׁהוּא."]) ∧
    (acquires2594 true = "money") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeavenAcquiresByMoney
