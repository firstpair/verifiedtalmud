import VerifiedTalmud.Catalog
/-! 24a:4–5. The general prohibition concerns marital relations during mourning. Shmuel separately classifies Shabbat practices. The first group is peh ḥet zayin and the second is nun tav reish. -/
namespace Talmud.MourningAndTheTwoMnemonics
open Catalog

def paragraph4 : List String := ["אמר", "רפרם", "בר", "פפא", "תנא", "באבל", "רבתי", "אבל", "אסור", "לשמש", "מטתו", "בימי", "אבלו", "ומעשה", "באחד", "ששימש", "מטתו", "בימי", "אבלו", "ושמטו", "חזירים", "את", "גוייתו"]
def paragraph5 : List String := ["אמר", "שמואל", "פח\"ז", "חובה", "נת\"ר", "רשות"]

def words : List String := paragraph4 ++ paragraph5
abbrev banned178 (mourning relations : Bool) := mourning && relations
abbrev rite178 (firstGroup : Bool) := if firstGroup then "obligatory" else "optional"

def inPassage (p : Person) : Bool :=
  if p = «rafram-(i)» then decide ((words.drop 1).take 3 = ["רפרם", "בר", "פפא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 1 = ["שמואל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rafram-(i)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 13 = ["אמר", "רפרם", "בר", "פפא", "תנא", "באבל", "רבתי", "אבל", "אסור", "לשמש", "מטתו", "בימי", "אבלו"]) ∧
    (banned178 true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rafram-(i)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 6 = ["אמר", "שמואל", "פח\"ז", "חובה", "נת\"ר", "רשות"]) ∧
    (rite178 true = "obligatory" ∧ rite178 false = "optional") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MourningAndTheTwoMnemonics
