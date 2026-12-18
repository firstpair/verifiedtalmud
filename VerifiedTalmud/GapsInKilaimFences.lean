import VerifiedTalmud.Catalog
/-! 1:8:3. Gap in handbreadths; less than three is closed. Permitted if standing exceeds open. -/
namespace Talmud.GapsInKilaimFences
open Catalog

def words : List String := ["נִמְצֵאתָ", "אוֹמֵר", "לְעִנְיַין", "כִּלָאַיִם.", "כָּל", "הַפָּחוּת", "מִשְּׁלֹשָׁה", "כְסָתוּם.", "מִשְּׁלֹשָׁה", "וְעַד", "אַרְבָּעָה.", "אִם", "הָעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ", "מוּתָּר.", "וְאִם", "הַפָּרוּץ", "רָבָה", "עַל", "הָעוֹמֵד", "אָסוּר.", "מִד׳", "וְעַד", "עֶשֶׂר.", "אִם", "הָעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ", "מוּתָּר.", "אִם", "הַפָּרוּץ", "רָבָה", "עַל", "הָעוֹמֵד.", "כְּנֶגֶד", "הָעוּמֵד", "מוּתָּר.", "כְּנֶגֶד", "הַפָּרוּץ", "אָסוּר.", "יוֹתֵר", "מֵעֶשֶׂר.", "אַף", "עַל", "פִּי", "שֶׁהָעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ.", "כְּנֶגֶד", "הָעוֹמֵד", "מוּתָּר.", "כְּנֶגֶד", "הַפָּרוּץ", "אָסוּר."]

abbrev permitted2809 (gap standing breach : Nat) : Bool := gap < 3 || standing > breach

theorem textualCase  :
    ((words.drop 4).take 4 = ["כָּל", "הַפָּחוּת", "מִשְּׁלֹשָׁה", "כְסָתוּם."]) ∧
    (permitted2809 2 0 5 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 6 = ["אִם", "הָעוֹמֵד", "רָבָה", "עַל", "הַפָּרוּץ", "מוּתָּר."]) ∧
    (permitted2809 3 5 2 = true ∧ permitted2809 3 2 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GapsInKilaimFences
