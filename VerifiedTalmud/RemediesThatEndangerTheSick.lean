import VerifiedTalmud.Catalog
/-! 28b:13. The five flags record a hornet sting, a thorn, an abscess, a painful eye and fever. Any one of them makes bathing dangerous. The first flag says the food is radish rather than beet, the second that the illness is fever rather than chills. Radish suits fever and beet suits chills; the reverse is dangerous. -/
namespace Talmud.RemediesThatEndangerTheSick
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "זיבורא", "ודחרזיה", "סילוא", "וסמטא", "ודכאיב", "ליה", "עינא", "ואתי", "עילויה", "אישתא", "כולהו", "בי", "בני", "סכנתא", "חמה", "לחמה", "וסילקא", "לצינא", "וחילופא", "סכנתא", "חמימי", "לעקרבא", "וקרירי", "לזיבורא", "וחילופא", "סכנתא", "חמימי", "לסילוא", "וקרירי"]

abbrev bathDangerous (hornetSting thorn abscess sorEye fever : Bool) := hornetSting || thorn || abscess || sorEye || fever
abbrev foodHelps (radish fever : Bool) := radish == fever

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יהודה", "זיבורא"]) else
  false

theorem textualCase (h t a e f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 13).take 4 = ["כולהו", "בי", "בני", "סכנתא"]) ∧
    (bathDangerous h t a e f = false ↔ h = false ∧ t = false ∧ a = false ∧ e = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> cases a <;> cases e <;> cases f <;> decide

theorem consequence (r f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 17).take 6 = ["חמה", "לחמה", "וסילקא", "לצינא", "וחילופא", "סכנתא"]) ∧
    (foodHelps r f = true ↔ (r = true ∧ f = true) ∨ (r = false ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

end Talmud.RemediesThatEndangerTheSick
