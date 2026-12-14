import VerifiedTalmud.Catalog
/-! 111b:2–3. Five shades are stated and two more are added in another version. The rule ties a harmful shade to hard thorns. Rav Kahana, whom Rav Ashi saw avoiding every shade, has namesakes and is not modeled. -/
namespace Talmud.HarmfulShades
open Catalog

def paragraph2 : List String := ["חמשה", "טולי", "הוי", "טולא", "דדיקלא", "יחידא", "טולא", "דכנדא", "טולא", "דפרחא", "טולא", "דזרדתא", "איכא", "דאמרי", "אף", "טולא", "דארבא", "וטולא", "דערבתא", "כללא", "דמילתא", "כל", "דנפיש", "ענפיה", "קשי", "טוליה"]
def paragraph3 : List String := ["וכל", "דקשי", "סילויה", "קשי", "טולי'", "לבר", "מכרו", "משא", "אע\"ג", "דקשי", "סילויה", "לא", "קשי", "טוליה", "דאמרה", "לה", "שידא", "לברה", "פירחי", "נפשיך", "מכרו", "משא", "דאיהו", "הוא", "דקטיל", "לאבוך", "וקטיל", "לדידיה", "אמר", "רב", "אשי", "חזינא", "לרב", "כהנא", "דפריש", "מכולהו", "טולי"]

def words : List String := paragraph2 ++ paragraph3
abbrev harmfulShade (hardThorns karuMasha : Bool) := hardThorns && !karuMasha

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 54).take 4 = ["אמר", "רב", "אשי", "חזינא"]) else
  false

theorem textualCase (f e : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["חמשה", "טולי", "הוי"] ∧
     (words.drop 12).take 7 = ["איכא", "דאמרי", "אף", "טולא", "דארבא", "וטולא", "דערבתא"]) ∧
    (f = 5 → e = 2 → f + e = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 31).take 3 = ["לבר", "מכרו", "משא"]) ∧
    (harmfulShade true k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.HarmfulShades
