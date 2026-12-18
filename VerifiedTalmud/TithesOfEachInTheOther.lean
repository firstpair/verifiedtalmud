import VerifiedTalmud.Catalog
/-! 7:6:1. The flag says whether he named one in the other. He named it. -/
namespace Talmud.TithesOfEachInTheOther
open Catalog

def words : List String := ["משנה:", "הָיוּ", "לְפָנָיו", "שְׁתֵי", "כַלְכָּלוֹת", "שֶׁל", "טֵבֵל", "וְאָמַר", "מַעְשְׂרוֹת", "שֶׁל", "זוּ", "בְזוּ", "וְשֶׁל", "זוּ", "בְזוּ", "הָרִאשׁוֹנָה", "מְעוֹשֶּׂרֶת.", "מַעְשְׂרוֹתֵיהֶם", "מַעְשְׂרוֹת", "כַּלְכָּלָה", "בַחֲבֵירָתָהּ", "קָרָא", "לָהּ", "שֵׁם."]

abbrev firstTithed3134 (crossNamed : Bool) : Bool := crossNamed

theorem textualCase  :
    ((words.drop 7).take 10 = ["וְאָמַר", "מַעְשְׂרוֹת", "שֶׁל", "זוּ", "בְזוּ", "וְשֶׁל", "זוּ", "בְזוּ", "הָרִאשׁוֹנָה", "מְעוֹשֶּׂרֶת."]) ∧
    (firstTithed3134 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 7 = ["מַעְשְׂרוֹתֵיהֶם", "מַעְשְׂרוֹת", "כַּלְכָּלָה", "בַחֲבֵירָתָהּ", "קָרָא", "לָהּ", "שֵׁם."]) ∧
    (firstTithed3134 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TithesOfEachInTheOther
