import VerifiedTalmud.Catalog
/-! 55b:7, 55b:8. Use the identification of the tanner’s apron given by Rabba bar bar Ḥana. Compare it only with the three coverings expressly permitted in this clause. For the six examples of rain protection, test thick sackcloth, sheet and coarse curtain against box, basket and mat. Any wearer qualifies. Each permitted covering also falls outside the ordinary clothing vow. -/
namespace Talmud.ClothingAndRainProtection
open Catalog

def paragraph7 : List String := ["גמ׳", "תניא", "הנודר", "מן", "הכסות", "מותר", "בשק", "וביריעה", "ובחמילה", "ואסור", "בפונדא", "ובפסקיא", "ובסקורטיא", "ובקטבליא", "ואנפליא", "ופליניא", "ומכנסים", "וכובע", "מאי", "איסקורטי", "אמר", "רבה", "בר", "בר", "חנה", "כיתונא", "דצלא"]
def paragraph8 : List String := ["תניא", "יוצאין", "בשק", "עבה", "ובסגוס", "עבה", "וביריעה", "ובחמילה", "מפני", "הגשמים", "אבל", "לא", "בתיבה", "ולא", "בקופה", "ולא", "במחצלת", "מפני", "הגשמים", "הרועים", "יוצאין", "בשקים", "ולא", "רועים", "בלבד", "אמרו", "אלא", "כל", "אדם", "אלא", "שדברו", "חכמים", "בהווה:"]
def words : List String := paragraph7 ++ paragraph8

inductive Item where
  | tannerApron | sackcloth | sheet | curtain | box | basket | mat
  deriving DecidableEq
def worn : Item → Bool
  | .tannerApron => true
  | _ => false
def forRain : Item → Bool
  | .sackcloth | .sheet | .curtain => true
  | _ => false

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 21).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem apron :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 5).take 4 = ["מותר", "בשק", "וביריעה", "ובחמילה"] ∧
     (words.drop 18).take 9 = ["מאי", "איסקורטי", "אמר", "רבה", "בר", "בר", "חנה", "כיתונא", "דצלא"]) ∧
    (worn .tannerApron = true ∧ worn .sackcloth = false ∧ worn .sheet = false ∧ worn .curtain = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem ordinary (x : Item) :
    ((words.drop 37).take 7 = ["אבל", "לא", "בתיבה", "ולא", "בקופה", "ולא", "במחצלת"] ∧
     (words.drop 49).take 7 = ["ולא", "רועים", "בלבד", "אמרו", "אלא", "כל", "אדם"]) ∧
    (forRain x = true ↔ worn x = false ∧ (x = .sackcloth ∨ x = .sheet ∨ x = .curtain)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ClothingAndRainProtection
