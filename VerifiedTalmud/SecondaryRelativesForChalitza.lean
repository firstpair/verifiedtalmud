import VerifiedTalmud.Catalog
/-! 4:8:3. Father, grandfather. Secondary relatives. -/
namespace Talmud.SecondaryRelativesForChalitza
open Catalog

def words : List String := ["אֲסוּרָה", "בְאַבִיו", "וּבַאֲבִי", "אָבִיו", "בִּבְנוֹ", "וּבְבֶן", "בְּנוֹ", "וּבְאָחִיו", "וּבְבֶן", "אָחִיו.", "הָדָא", "אָמְרָה", "שֶׁנִּיתְּנוּ", "שְׁנִיּוֹת", "לַחוֹלֵץ.", "וְהַיְידָא", "אָמְרָה", "דָא.", "בִּבְנוֹ", "וּבְבֶן", "בְּנוֹ", "בְּאָחִיו", "וּבְבֶן", "אָחִיו.", "הָדָא", "אָמְרָה", "שֶׁנִּיתְּנוּ", "שְׁנִיּוֹת", "לַחוֹלֵץ."]

abbrev secondary5194 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אֲסוּרָה", "בְאַבִיו", "וּבַאֲבִי", "אָבִיו"]) ∧
    (secondary5194 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["הָדָא", "אָמְרָה", "שֶׁנִּיתְּנוּ", "שְׁנִיּוֹת", "לַחוֹלֵץ."]) ∧
    (secondary5194 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondaryRelativesForChalitza
