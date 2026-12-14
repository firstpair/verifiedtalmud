import VerifiedTalmud.Catalog
/-! 70a:12. He was told to wait until Rav Yehuda’s attendant had taken his portion. A ban for the insult and a proclamation that he is a slave, since he habitually called others slaves. -/
namespace Talmud.ButcherShopInsult
open Catalog

def words : List String := ["ההוא", "גברא", "דמנהרדעא", "דעל", "לבי", "מטבחיא", "בפומבדיתא", "אמר", "להו", "הבו", "לי", "בישרא", "אמרו", "ליה", "נטר", "עד", "דשקיל", "לשמעיה", "דרב", "יהודה", "בר", "יחזקאל", "וניתיב", "לך", "אמר", "מאן", "יהודה", "בר", "שויסקאל", "דקדים", "לי", "דשקל", "מן", "קמאי", "אזלו", "אמרו", "ליה", "לרב", "יהודה", "שמתיה", "אמרו", "רגיל", "דקרי", "אינשי", "עבדי", "אכריז", "עליה", "דעבדא", "הוא"]

abbrev sanctions (insulted callsOthersSlaves : Bool) : Nat := (if insulted then 1 else 0) + (if callsOthersSlaves then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 19).take 3 = ["יהודה", "בר", "יחזקאל"]) else
  false

theorem textualCase (attendant man : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 14).take 8 = ["נטר", "עד", "דשקיל", "לשמעיה", "דרב", "יהודה", "בר", "יחזקאל"]) ∧
    (attendant = 1 → man = attendant + 1 → man = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 39).take 1 = ["שמתיה"] ∧
     (words.drop 45).take 4 = ["אכריז", "עליה", "דעבדא", "הוא"]) ∧
    (sanctions true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ButcherShopInsult
