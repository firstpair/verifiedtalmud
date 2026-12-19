import VerifiedTalmud.Catalog
/-! 1:3:3. Permit both. Trees here, seeds there. -/
namespace Talmud.TreesVersusSeeds
open Catalog

def words : List String := ["וַחֲכָמִים", "מַתִּירִין", "בָּזֶה", "וּבָזֶה.", "מָהוּ", "בָּזֶה", "וּבָזֶה.", "בֵּין", "שֶׁשָּׁתוּ", "קוֹדֶם", "לָרֶגֶל", "בֵּין", "שֶׁלֹּא", "שָׁתוּ", "קוֹדֶם", "לָרֶגֶל.", "אֶלָּא", "כָּאן", "בָּאִילָן", "כָּאן", "בִּזְרָעִים."]

abbrev permit3903 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["וַחֲכָמִים", "מַתִּירִין", "בָּזֶה", "וּבָזֶה."]) ∧
    (permit3903 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 5 = ["אֶלָּא", "כָּאן", "בָּאִילָן", "כָּאן", "בִּזְרָעִים."]) ∧
    (permit3903 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TreesVersusSeeds
