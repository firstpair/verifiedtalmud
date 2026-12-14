import VerifiedTalmud.Catalog
/-! 18b:5–7. The first flag marks damage on the injured party’s land, the second an innocuous ox; Rabbi Tarfon makes the owner pay full damages there, and the Gemara affirms that he pays only from the animal’s body. The first flag marks the a fortiori argument from Goring in the public domain, the second damage on the injured party’s land; with both he derives full payment. -/
namespace Talmud.TarfonPaysFromTheBody
open Catalog

def paragraph5 : List String := ["וטעמא", "מאי", "אמור", "רבנן", "חצי", "נזק", "דשני", "ולא", "אייעד", "ובפלוגתא", "דרבי", "טרפון", "ורבנן", "קמיפלגי"]
def paragraph6 : List String := ["אימור", "דשמעת", "ליה", "לר'", "טרפון", "נזק", "שלם", "מגופו", "מי", "שמעת", "ליה"]
def paragraph7 : List String := ["אין", "מהיכא", "מייתי", "לה", "מקרן", "מרשות", "הרבים"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev fullFromBody (onOwnersLand innocuous : Bool) := onOwnersLand && innocuous
abbrev derivedFromPublicGoring (kalVachomer onOwnersLand : Bool) := kalVachomer && onOwnersLand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 10).take 3 = ["דרבי", "טרפון", "ורבנן"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 14).take 7 = ["אימור", "דשמעת", "ליה", "לר'", "טרפון", "נזק", "שלם"]) ∧
    (fullFromBody true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 26).take 6 = ["מהיכא", "מייתי", "לה", "מקרן", "מרשות", "הרבים"]) ∧
    (derivedFromPublicGoring true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TarfonPaysFromTheBody
