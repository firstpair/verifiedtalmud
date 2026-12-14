import VerifiedTalmud.Catalog
/-! 46a:12–13. The count rises by one when “Who is good and does good” is treated as biblical. The flag marks that laborers omit the blessing. -/
namespace Talmud.GoodAndBeneficentStatus
open Catalog

def paragraph12 : List String := ["רב", "ששת", "מתרץ", "לטעמיה", "דכ\"ע", "עד", "הזן", "מ\"ד", "שתים", "ושלש", "שפיר", "ומ\"ד", "שלש", "וארבע", "קסבר", "הטוב", "והמטיב", "דאורייתא", "היא"]
def paragraph13 : List String := ["אמר", "רב", "יוסף", "תדע", "דהטוב", "והמטיב", "לאו", "דאורייתא", "שהרי", "פועלים", "עוקרים", "אותה"]

def words : List String := paragraph12 ++ paragraph13
abbrev blessings (tovBiblical : Bool) (basic : Nat) := if tovBiblical then basic + 1 else basic
abbrev biblical (workersOmit : Bool) := !workersOmit

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 2 = ["רב", "ששת"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 20).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 12).take 7 = ["שלש", "וארבע", "קסבר", "הטוב", "והמטיב", "דאורייתא", "היא"]) ∧
    (blessings false 3 = 3 ∧ blessings true 3 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 27).take 4 = ["שהרי", "פועלים", "עוקרים", "אותה"]) ∧
    (biblical w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.GoodAndBeneficentStatus
