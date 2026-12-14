import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 58a:12–14. The first flag marks items the owner must replace if lost, the second consecrated items. Those he must replace count as his and have overreaching. He calls the recitation reversed: liability follows responsibility, as in Rabbi Shimon’s ruling. -/
namespace Talmud.ConsecratedItemsAndOverreaching
open Catalog

def paragraph12 : List String := ["ר\"ש", "אומר", "קדשים", "שחייב", "באחריותן", "יש", "להן", "אונאה", "ושאינו", "חייב", "באחריותן", "אין", "להן", "אונאה:", "תני", "תנא", "קמיה", "דר'", "יצחק", "בר", "אבא"]
def paragraph13 : List String := ["קדשים", "שחייב", "באחריותן", "חייב", "שאני", "קורא", "בהן", "בה'", "וכחש", "ושאינו", "חייב", "באחריותן", "פטור", "שאני", "קורא", "בהן", "בעמיתו", "וכחש"]
def paragraph14 : List String := ["אמר", "ליה", "כלפי", "לייא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev hasOnaah (responsible consecrated : Bool) := responsible || !consecrated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-abba» then decide ((words.drop 18).take 3 = ["יצחק", "בר", "אבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yitzhak-b-abba» = true ∧
     (words.drop 2).take 6 = ["קדשים", "שחייב", "באחריותן", "יש", "להן", "אונאה"]) ∧
    (hasOnaah r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r c : Bool) :
    (inPassage «rabbi-yitzhak-b-abba» = true ∧
     (words.drop 41).take 2 = ["כלפי", "לייא"]) ∧
    (hasOnaah true c = true ∧ (hasOnaah r c = false ↔ (r = false ∧ c = true))) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.ConsecratedItemsAndOverreaching
