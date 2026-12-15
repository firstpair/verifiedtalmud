import VerifiedTalmud.Catalog
/-! 101b:2–4. The first flag says the niches are cut at the corners, the second that they are cut deeper, lower down. Corner niches at the same level would touch. He cuts them deeper; the same is needed for Rabbi Shimon’s four caves, so deepened niches never touch. Rabbi Shimon of the mishna (Bava Batra 6:8) is the Tanna Rabbi Shimon bar Yoḥai. -/
namespace Talmud.CatacombNichesDeepened
open Catalog

def paragraph2 : List String := ["לר'", "יוחנן", "דעביד", "להו", "בקרן", "זוית"]
def paragraph3 : List String := ["והא", "נגעי", "כוכין", "להדדי"]
def paragraph4 : List String := ["אמר", "רב", "אשי", "במעמיק", "דאי", "לא", "תימא", "הכי", "ארבע", "מערות", "לר'", "שמעון", "היכי", "עביד", "להו", "הא", "קא", "נגעי", "כוכין", "להדדי", "אלא", "במעמיק", "הכא", "נמי", "במעמיק"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev nichesTouch (atCorner deepened : Bool) : Bool := atCorner && !deepened

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["לר'", "יוחנן"]) else
  if p = «rav-ashi» then decide ((words.drop 10).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 20).take 2 = ["לר'", "שמעון"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 4 = ["והא", "נגעי", "כוכין", "להדדי"]) ∧
    (nichesTouch true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 4 = ["אמר", "רב", "אשי", "במעמיק"]) ∧
    (nichesTouch c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CatacombNichesDeepened
