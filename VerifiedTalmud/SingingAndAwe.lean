import VerifiedTalmud.Catalog
/-! 9:12:3. Rav Ḥisda contrasts two periods. -/
namespace Talmud.SingingAndAwe
open Catalog

def words : List String := ["אָמַר", "רַב", "חִסְדָּא.", "בָּרִאשׁוֹנָה", "הָיְתָה", "אֵימַת", "סַנְהֶדְרִין", "עֲלֵיהֶן", "וְלֹא", "הָיוּ", "אוֹמְרִים", "דִּבְרֵי", "נְבָלָה", "בְשִׁיר.", "אֲבָל", "עַכְשָׁיו", "שֶׁאֶין", "אֵימַת", "סַנְהֶדְרִין", "עֲלֵיהֶן", "הֵן", "אוֹמְרִים", "דִּבְרֵי", "נְבָלָה", "בְשִׁיר."]

def refrain (p : Person) (now : Bool) := if p = «rav-chisda» then (words.drop (if now then 21 else 10)).take 4 else []
def denied (p : Person) (now : Bool) := if p = «rav-chisda» then words[if now then 16 else 8]? else none
theorem repeated : refrain «rav-chisda» false = refrain «rav-chisda» true ∧
    (words.drop 5).take 3 = (words.drop 17).take 3 ∧ (refrain «rav-chisda» true).length = 4 := by decide
theorem change : denied «rav-chisda» false = some "וְלֹא" ∧ denied «rav-chisda» true = some "שֶׁאֶין" ∧
    denied «rav-chisda» false ≠ denied «rav-chisda» true := by decide

end Talmud.SingingAndAwe
