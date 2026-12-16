import VerifiedTalmud.Catalog
/-! 8:2:7. True for first designates the earlier offering. In this branch the later one is voluntary. The purity branch reverses the roles. The separate purification offering remains doubtful and is outside the pair. -/
namespace Talmud.ConditionalAllocationOfTheTwoOfferings
open Catalog

def words : List String := ["מוֹנֶה", "שְׁלֹשִׁים", "יוֹם", "וּמֵבִיא", "קָרְבְּנוֹתָיו", "שְׁלֵמִין", "וּמַתְנֶה", "עֲלֵיהֶן", "וְאוֹמֵר.", "אִם", "טָמֵא", "הָיִיתִי", "הָעוֹלָה", "הָרִאשֹׁנָה", "חוֹבָה", "וְזוֹ", "נְדָבָה.", "וְאִם", "טָהוֹר", "הָיִיתִי", "הָעוֹלָה", "הָרִאשׁוֹנָה", "נְדָבָה", "וְזוֹ", "חוֹבָה.", "וְהַחַטָּאת", "סָפֵק.", "וּמְגַלֵּחַ", "רֹאשׁוֹ", "וּזְקָנוֹ", "וְגַבּוֹת", "עֵינָיו", "כול׳."]

abbrev required403 (impure first : Bool) := impure == first

theorem textualCase (f : Bool) :
    ((words.drop 9).take 8 = ["אִם", "טָמֵא", "הָיִיתִי", "הָעוֹלָה", "הָרִאשֹׁנָה", "חוֹבָה", "וְזוֹ", "נְדָבָה."]) ∧
    (required403 true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (i : Bool) :
    ((words.drop 17).take 10 = ["וְאִם", "טָהוֹר", "הָיִיתִי", "הָעוֹלָה", "הָרִאשׁוֹנָה", "נְדָבָה", "וְזוֹ", "חוֹבָה.", "וְהַחַטָּאת", "סָפֵק."]) ∧
    (required403 i true ≠ required403 i false ∧ required403 i false = !i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ConditionalAllocationOfTheTwoOfferings
