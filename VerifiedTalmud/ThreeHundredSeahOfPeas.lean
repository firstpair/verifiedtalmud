import VerifiedTalmud.Catalog
/-! 7:3:16. One seah sown gave three hundred. Without the bad dew it would have produced twice as much: six hundred seah. -/
namespace Talmud.ThreeHundredSeahOfPeas
open Catalog

def words : List String := ["מַעֲשֶׂה", "בְאֶחָד", "שֶׁזָּרַע", "סְאָה", "שֶׁל", "אֲפוּנִים", "וְעָשָׂת", "שְׁלֹשׁ", "מְאוֹת", "סְאִין.", "אָמְרוּ", "לוֹ", "הִתְחִיל", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "לְבָרְכָךְ.", "אָמַר", "לוֹן", "אָזְלוּן", "לְכוֹן", "דִּי", "יִנְחָת", "טַלָּא", "בִישָׁא", "עֲלֵיהּ", "דִּי", "לָא", "כֵן", "בִּכְפֵלָא", "הֲוָות", "מַעֲבִיד."]

abbrev sown : Nat := 1
abbrev reaped : Nat := 300
abbrev withoutDew : Nat := 2 * reaped

theorem textualCase  :
    ((words.drop 2).take 7 = ["שֶׁזָּרַע", "סְאָה", "שֶׁל", "אֲפוּנִים", "וְעָשָׂת", "שְׁלֹשׁ", "מְאוֹת"]) ∧
    (reaped = 300 * sown) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 5 = ["דִּי", "לָא", "כֵן", "בִּכְפֵלָא", "הֲוָות"]) ∧
    (withoutDew = 600 ∧ reaped < withoutDew) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeHundredSeahOfPeas
