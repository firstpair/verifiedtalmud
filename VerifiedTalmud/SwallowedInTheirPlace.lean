import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 21a:6. The first number is the ten miracles of the mishna, the second the miracles added. Rav Shemaya adds one, the earthenware shards swallowed where they lay, so the count would exceed ten. With the same numbers: Abaye adds the crop, the feathers, the ashes of the inner altar and the ashes of the Candelabrum, counted here as four. With Rav Shemaya’s shards that is five beyond the ten; the Gemara answers that the mishna counts only miracles outside the Sanctuary. -/
namespace Talmud.SwallowedInTheirPlace
open Catalog

def words : List String := ["ותו", "ליכא", "והתניא", "רב", "שמעיה", "בקלנבו", "שברי", "כלי", "חרס", "נבלעין", "במקומן", "ואמר", "אביי", "מוראה", "ונוצה", "ודישון", "מזבח", "הפנימי", "ודישון", "המנורה", "נבלעין", "במקומן"]

abbrev templeMiracles (listed added : Nat) : Nat := listed + added

def inPassage (p : Person) : Bool :=
  if p = «rav-shemaya» then decide ((words.drop 3).take 3 = ["רב", "שמעיה", "בקלנבו"]) else
  if p = «abaye» then decide ((words.drop 11).take 3 = ["ואמר", "אביי", "מוראה"]) else
  false

theorem textualCase  :
    (inPassage «rav-shemaya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 9 = ["והתניא", "רב", "שמעיה", "בקלנבו", "שברי", "כלי", "חרס", "נבלעין", "במקומן"]) ∧
    (templeMiracles 10 1 > 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-shemaya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 9 = ["מוראה", "ונוצה", "ודישון", "מזבח", "הפנימי", "ודישון", "המנורה", "נבלעין", "במקומן"]) ∧
    (templeMiracles 10 (1 + 4) = 15) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SwallowedInTheirPlace
