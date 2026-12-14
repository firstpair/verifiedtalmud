import VerifiedTalmud.Catalog
/-! 23b:10–11. Forehead and chin are counted once; eyebrow, eye and cheek once per side. Rabbi Yoḥanan lists them in the plural for the whole face (two sides); Ḥasa, reported by Rava, lists one of each, for one side. Ḥasa has no catalog entry and is not linked. The first flag marks the view that the Rabbis require the whole form (Rabbi Yoḥanan), the second a form on one side only. Ḥasa follows the view that part of the form suffices, the first flag false. -/
namespace Talmud.WholeFaceOrOneSide
open Catalog

def paragraph10 : List String := ["אמר", "ר'", "ירמיה", "בר", "אבא", "אמר", "רבי", "יוחנן", "מצח", "והגבינים", "והעינים", "והלסתות", "וגבות", "הזקן", "עד", "שיהו", "כולם", "כאחד", "רבא", "אמר", "חסא", "מצח", "והגבן", "והעין", "והלסת", "וגבת", "הזקן", "עד", "שיהו", "כולם", "כאחת"]
def paragraph11 : List String := ["ולא", "פליגי", "הא", "כמ\"ד", "כל", "צורת", "הא", "כמ\"ד", "מצורת"]

def words : List String := paragraph10 ++ paragraph11
abbrev featuresRequired (sides : Nat) : Nat := 2 + 3 * sides
abbrev impureByForm (wholeFaceView oneSideOnly : Bool) := !(wholeFaceView && oneSideOnly)

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 2).take 6 = ["ירמיה", "בר", "אבא", "אמר", "רבי", "יוחנן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 3 = ["רבי", "יוחנן", "מצח"]) else
  if p = «rava» then decide ((words.drop 18).take 3 = ["רבא", "אמר", "חסא"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 10 = ["מצח", "והגבינים", "והעינים", "והלסתות", "וגבות", "הזקן", "עד", "שיהו", "כולם", "כאחד"]) ∧
    (s = 2 → featuresRequired s = 8 ∧ featuresRequired 1 = 5) := by
  refine ⟨by decide, ?_⟩
  unfold featuresRequired
  omega

theorem consequence (w : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 2 = ["ולא", "פליגי"]) ∧
    (impureByForm true true = false ∧ impureByForm false true = true ∧ impureByForm w false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WholeFaceOrOneSide
