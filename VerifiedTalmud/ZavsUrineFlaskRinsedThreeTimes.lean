import VerifiedTalmud.Catalog
/-! 79b:1–2. The number counts fillings with water; after the first and second it is impure, after the third pure. Without water, even the tenth time leaves it impure; the first tanna is Rabbi Yehuda, who holds that a substance in its own kind is not nullified. (Rabbi Eliezer ben Ya’akov’s dissent is left unnamed as an identical-entry case.) -/
namespace Talmud.ZavsUrineFlaskRinsedThreeTimes
open Catalog

def paragraph1 : List String := ["תנו", "רבנן", "חרסן", "של", "זב", "וזבה", "פעם", "ראשון", "ושני", "טמא", "שלישי", "טהור"]
def paragraph2 : List String := ["במה", "דברים", "אמורים", "שנתן", "לתוכו", "מים", "אבל", "לא", "נתן", "לתוכו", "מים", "אפילו", "עשירי", "טמא", "רבי", "אליעזר", "בן", "יעקב", "אומר", "שלישי", "אע\"פ", "שלא", "נתן", "לתוכו", "מים", "טהור", "מאן", "שמעת", "ליה", "דאמר", "מין", "במינו", "לא", "בטיל", "רבי", "יהודה"]

def words : List String := paragraph1 ++ paragraph2
abbrev shardImpure (rinse : Nat) (water : Bool) : Bool := if water then decide (rinse ≤ 2) else true
abbrev speciesNullified (p : Person) : Bool := p ≠ «rabbi-yehudah-b-ilai»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 46).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["פעם", "ראשון", "ושני", "טמא", "שלישי", "טהור"]) ∧
    (shardImpure 1 true = true ∧ shardImpure 2 true = true ∧ shardImpure 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 8 = ["אבל", "לא", "נתן", "לתוכו", "מים", "אפילו", "עשירי", "טמא"]) ∧
    (shardImpure 10 false = true ∧ speciesNullified «rabbi-yehudah-b-ilai» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZavsUrineFlaskRinsedThreeTimes
