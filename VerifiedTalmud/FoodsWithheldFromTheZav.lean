import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 18a:15–16. Count the etrog, eggs and old wine once each; the other versions add fatty meat or white wine. The flags mark food that brings on an emission and food on the listed acrostics. He withholds both kinds while the zav is examined. Rabbi Yehuda ben Beteira, in whose name he speaks, has two catalog entries and is not linked. -/
namespace Talmud.FoodsWithheldFromTheZav
open Catalog

def paragraph15 : List String := ["תניא", "סומכוס", "אמר", "משום", "ר'", "מאיר", "אין", "מאכילין", "אותו", "לא", "אב\"י", "ואמרי", "לה", "לא", "אבב\"י", "ויש", "אומרים", "אף", "לא", "יין", "לבן", "לא", "אב\"י", "לא", "אתרוג", "ולא", "ביצים", "ולא", "יין", "ישן", "ואמרי", "לה", "לא", "אבב\"י", "לא", "אתרוג", "ולא", "ביצים", "ולא", "בשר", "שמן", "ולא", "יין", "ישן", "ויש", "אומרים", "אף", "לא", "יין", "לבן", "מפני", "שהיין", "לבן", "מביא", "את", "האדם", "לידי", "טומאה"]
def paragraph16 : List String := ["תנו", "רבנן", "זב", "תולין", "לו", "במאכל", "וכל", "מיני", "מאכל", "אלעזר", "בן", "פנחס", "אומר", "משום", "רבי", "יהודה", "בן", "בתירא", "אין", "מאכילין", "אותו", "לא", "חגב\"י", "ולא", "גב\"ם", "ולא", "כל", "דברים", "המביאין", "לידי", "טומאה", "לא", "חגב\"י", "לא", "חלב", "ולא", "גבינה", "ולא", "ביצה", "ולא", "יין", "ולא", "גב\"ם", "מי", "גריסין", "של", "פול", "ובשר", "שמן", "ומרייס"]

def words : List String := paragraph15 ++ paragraph16
abbrev withheld (etrog eggs oldWine : Nat) : Nat := etrog + eggs + oldWine
abbrev mayFeed (bringsImpurity listed : Bool) : Bool := !bringsImpurity && !listed

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 1).take 3 = ["סומכוס", "אמר", "משום"]) else
  if p = «rabbi-meir» then decide ((words.drop 5).take 4 = ["מאיר", "אין", "מאכילין", "אותו"]) else
  if p = «elazar-b-pinehas» then decide ((words.drop 67).take 4 = ["אלעזר", "בן", "פנחס", "אומר"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «elazar-b-pinehas» = true ∧
     (words.drop 23).take 7 = ["לא", "אתרוג", "ולא", "ביצים", "ולא", "יין", "ישן"]) ∧
    (a = 1 → b = 1 → c = 1 → withheld a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold withheld
  omega

theorem consequence (i l : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «elazar-b-pinehas» = true ∧
     (words.drop 83).take 6 = ["ולא", "כל", "דברים", "המביאין", "לידי", "טומאה"]) ∧
    (mayFeed i l = true ↔ i = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases l <;> decide

end Talmud.FoodsWithheldFromTheZav
