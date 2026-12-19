import VerifiedTalmud.Catalog
/-! 2:4:4. Yes. Different: in a book. -/
namespace Talmud.BookHereAndBookThere
open Catalog

def words : List String := ["הָכָא", "כְּתִיב", "סֵפֶר", "וְהָכָא", "כְּתִיב", "סֵפֶר.", "הָכָא", "אַתְּ", "אָמַר.", "כָּל", "דָּבָר", "שֶׁהוּא", "כְתָלוּשׁ.", "וְהָכָא", "[אַתְּ]", "אָמַר", "הָכֵין.", "אָמַר", "לֵיהּ.", "שַׁנְיָיה", "הִיא", "הָכָא", "דִּכְתִיב", "בַּסֵּפֶר."]

abbrev differs3913 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["הָכָא", "כְּתִיב", "סֵפֶר", "וְהָכָא", "כְּתִיב", "סֵפֶר."]) ∧
    (differs3913 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 5 = ["שַׁנְיָיה", "הִיא", "הָכָא", "דִּכְתִיב", "בַּסֵּפֶר."]) ∧
    (differs3913 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BookHereAndBookThere
