import VerifiedTalmud.Catalog
/-! 72b:3–4. True records that she shows her arms and false that she spins with a rose at her face. Rav Yehuda and Rav Ḥisda report the two explanations. The flag records spinning with a rose at the face. His companion, Rav Ukva, is not identified with a catalog person here. -/
namespace Talmud.SpinningInTheMarket
open Catalog

def paragraph3 : List String := ["וטווה", "בשוק:", "אמר", "רב", "יהודה", "אמר", "שמואל", "במראה", "זרועותיה", "לבני", "אדם", "רב", "חסדא", "אמר", "אבימי", "בטווה", "ורד", "כנגד", "פניה:", "ומדברת", "עם", "כל", "אדם:", "אמר", "רב", "יהודה", "אמר", "שמואל", "במשחקת", "עם", "בחורים"]
def paragraph4 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "זימנא", "חדא", "הוה", "קאזילנא", "בתריה", "דרב", "עוקבא", "חזיתיה", "לההיא", "ערביא", "דהוה", "יתבה", "קא", "שדיא", "פילכה", "וטווה", "ורד", "כנגד", "פניה", "כיון", "דחזיתינן", "פסיקתיה", "לפילכה", "שדיתיה", "אמרה", "לי", "עולם", "הב", "לי", "פלך", "אמר", "בה", "רב", "עוקבא", "מילתא", "מאי", "אמר", "בה", "רבינא", "אמר", "טווה", "בשוק", "אמר", "בה", "רבנן", "אמרי", "מדברת", "עם", "כל", "אדם", "אמר", "בה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev baresArms (p : Person) : Option Bool := if p = «shmuel-(amora)» then some true else if p = «avimi» then some false else none
abbrev improper (spinsRose : Bool) := spinsRose

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  if p = «rav-chisda» then decide ((words.drop 12).take 1 = ["חסדא"]) else
  if p = «avimi» then decide ((words.drop 14).take 1 = ["אבימי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 32).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 7).take 4 = ["במראה", "זרועותיה", "לבני", "אדם"] ∧
     (words.drop 15).take 4 = ["בטווה", "ורד", "כנגד", "פניה:"]) ∧
    (baresArms «shmuel-(amora)» = some true ∧ baresArms «avimi» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 48).take 7 = ["קא", "שדיא", "פילכה", "וטווה", "ורד", "כנגד", "פניה"]) ∧
    (improper s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SpinningInTheMarket
