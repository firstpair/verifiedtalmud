import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 56a:12–13. The flags record sin in the matter of Uriah the Hittite and sin in other matters; Rav excludes the second. The flags record the statement that only the matter of Uriah was a sin and the statement that David accepted a slanderous report. -/
namespace Talmud.OnlyTheMatterOfUriah
open Catalog

def paragraph12 : List String := ["אמר", "רב", "כי", "מעיינת", "ביה", "בדוד", "לא", "משכחת", "ביה", "בר", "מדאוריה", "דכתיב", "(מלכים", "א", "טו,", "ה)", "רק", "בדבר", "אוריה", "החתי"]
def paragraph13 : List String := ["אביי", "קשישא", "רמי", "דרב", "אדרב", "מי", "אמר", "רב", "הכי", "והאמר", "רב", "קיבל", "דוד", "לשון", "הרע", "קשיא"]

def words : List String := paragraph12 ++ paragraph13
abbrev sinFound (inMatterOfUriah inOtherMatters : Bool) := inMatterOfUriah || inOtherMatters
abbrev contradiction (onlyUriah acceptedSlander : Bool) := onlyUriah && acceptedSlander

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "כי"]) else
  if p = «king-david» then decide ((words.drop 5).take 1 = ["בדוד"]) else
  if p = «uriah-the-hittite» then decide ((words.drop 18).take 2 = ["אוריה", "החתי"]) else
  if p = «abaye-the-elder» then decide ((words.drop 20).take 2 = ["אביי", "קשישא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav» = true ∧
     inPassage «king-david» = true ∧
     inPassage «uriah-the-hittite» = true ∧
     inPassage «abaye-the-elder» = true ∧
     (words.drop 6).take 5 = ["לא", "משכחת", "ביה", "בר", "מדאוריה"]) ∧
    (sinFound u false = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (o s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «king-david» = true ∧
     inPassage «uriah-the-hittite» = true ∧
     inPassage «abaye-the-elder» = true ∧
     (words.drop 31).take 5 = ["קיבל", "דוד", "לשון", "הרע", "קשיא"]) ∧
    (contradiction o s = true ↔ o = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

end Talmud.OnlyTheMatterOfUriah
