import VerifiedTalmud.Catalog
/-! 5:3:4. In the land. Abroad. -/
namespace Talmud.SellToGentilesInLand
open Catalog

def words : List String := ["מוֹכֵר", "לַגּוֹיִם", "בָּאָרֶץ", "וַאֲפִילוּ", "יוֹתֵר", "מִיכֵּן", "וּלְיִשְׂרָאֵל", "בְּחוּצָה", "לָאָרֶץ", "אֲפִילוּ", "מִן", "הַקָּנוּי", "בָּאָרֶץ."]

abbrev sells4983 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["מוֹכֵר", "לַגּוֹיִם", "בָּאָרֶץ"]) ∧
    (sells4983 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["וּלְיִשְׂרָאֵל", "בְּחוּצָה", "לָאָרֶץ"]) ∧
    (sells4983 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SellToGentilesInLand
