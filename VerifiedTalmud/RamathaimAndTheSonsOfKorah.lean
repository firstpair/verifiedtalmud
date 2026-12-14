import VerifiedTalmud.Catalog
/-! 14a:12. The flags mark two heights and that they face each other: רמתים is two heights, צופים that they look at one another. Rabbi Ḥanin’s reading follows; he is left unnamed, since the catalog has no plain Bavli Rabbi Ḥanin. The flags mark that they were Korah’s sons and that a place was set apart for them in Gehenna. Standing on it they did not die (Numbers 26:11). -/
namespace Talmud.RamathaimAndTheSonsOfKorah
open Catalog

def words : List String := ["רבי", "שמואל", "בר", "נחמני", "אמר", "אדם", "הבא", "משתי", "רמות", "שצופות", "זו", "את", "זו", "רבי", "חנין", "אמר", "אדם", "הבא", "מבני", "אדם", "שעומדין", "ברומו", "של", "עולם", "ומאן", "נינהו", "בני", "קרח", "דכתיב", "(במדבר", "כו,", "יא)", "ובני", "קרח", "לא", "מתו", "תנא", "משום", "רבינו", "מקום", "נתבצר", "להם", "בגיהנם", "ועמדו", "עליו"]

abbrev ramathaim (twoHeights facing : Bool) : Bool := twoHeights && facing
abbrev survived (sonsOfKorah placeInGehenna : Bool) : Bool := sonsOfKorah && placeInGehenna

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 4 = ["שמואל", "בר", "נחמני", "אמר"]) else
  if p = «korach» then decide ((words.drop 32).take 4 = ["ובני", "קרח", "לא", "מתו"]) else
  false

theorem textualCase (h f : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «korach» = true ∧
     (words.drop 5).take 5 = ["אדם", "הבא", "משתי", "רמות", "שצופות"]) ∧
    (ramathaim h f = true ↔ h = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

theorem consequence (s p : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «korach» = true ∧
     (words.drop 39).take 5 = ["מקום", "נתבצר", "להם", "בגיהנם", "ועמדו"]) ∧
    (survived s p = true ↔ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.RamathaimAndTheSonsOfKorah
