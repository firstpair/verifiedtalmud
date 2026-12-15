import VerifiedTalmud.Catalog
/-! 87b:10–11. The flags mark an olive tree and the qualifier “olive”. Rav Pappa: an olive grove is called an “olive vineyard”, never a vineyard without qualification. The flags mark a crop harvested with a sickle and the vineyard or standing grain named in the verses. “And a sickle” includes everything harvested with a sickle. -/
namespace Talmud.OliveVineyardAndAllCropsOfTheSickle
open Catalog

def paragraph10 : List String := ["וזית", "במה", "הצד", "אתי", "הוא", "גופיה", "כרם", "איקרי", "דכתיב", "(שופטים", "טו,", "ה)", "ויבער", "מגדיש", "ועד", "קמה", "ועד", "כרם", "זית", "אמר", "רב", "פפא", "כרם", "זית", "אקרי", "כרם", "סתמא", "לא", "אקרי"]
def paragraph11 : List String := ["מכל", "מקום", "קשיא", "אלא", "אמר", "שמואל", "אמר", "קרא", "וחרמש", "לרבות", "כל", "בעלי", "חרמש"]

def words : List String := paragraph10 ++ paragraph11
abbrev calledVineyard (olive qualified : Bool) := !olive || qualified
abbrev laborerMayEat (sickleCrop vineyardOrGrain : Bool) := sickleCrop || vineyardOrGrain

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 20).take 2 = ["רב", "פפא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 34).take 1 = ["שמואל"]) else
  false

theorem textualCase (q : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 7 = ["כרם", "זית", "אקרי", "כרם", "סתמא", "לא", "אקרי"]) ∧
    (calledVineyard true false = false ∧ calledVineyard true true = true ∧ calledVineyard false q = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (v s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 37).take 5 = ["וחרמש", "לרבות", "כל", "בעלי", "חרמש"]) ∧
    (laborerMayEat true v = true ∧ laborerMayEat false false = false ∧ laborerMayEat s true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

end Talmud.OliveVineyardAndAllCropsOfTheSickle
