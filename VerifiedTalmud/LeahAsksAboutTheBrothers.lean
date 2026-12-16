import VerifiedTalmud.Catalog
/-! 123a:16. The preceding marriage proposal concerns Rebecca’s sons. The passersby describe the elder, Esau, as robbing people. The verse describes Jacob. The report explains her distress about the match proposed for her with the elder brother. -/
namespace Talmud.LeahAsksAboutTheBrothers
open Catalog

def words : List String := ["והיתה", "יושבת", "על", "פרשת", "דרכים", "ומשאלת", "גדול", "מה", "מעשיו", "איש", "רע", "הוא", "מלסטם", "בריות", "קטן", "מה", "מעשיו", "(בראשית", "כה,", "כז)", "איש", "תם", "יושב", "אוהלים", "והיתה", "בוכה", "עד", "שנשרו", "ריסי", "עיניה"]

abbrev accounts536 (older : Bool) := if older then («esau»,"robbery") else («jacob»,"dwelling in tents")

def inPassage (p : Person) : Bool :=
  if p = «leah» then decide ((words.drop 0).take 2 = ["והיתה", "יושבת"]) else
  if p = «esau» then decide ((words.drop 6).take 1 = ["גדול"]) else
  if p = «jacob» then decide ((words.drop 14).take 1 = ["קטן"]) else
  false

theorem textualCase  :
    (inPassage «leah» = true ∧
     inPassage «esau» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 0).take 6 = ["והיתה", "יושבת", "על", "פרשת", "דרכים", "ומשאלת"] ∧
     (words.drop 6).take 8 = ["גדול", "מה", "מעשיו", "איש", "רע", "הוא", "מלסטם", "בריות"]) ∧
    (accounts536 true = («esau»,"robbery") ∧ «leah» ≠ «esau») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «leah» = true ∧
     inPassage «esau» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 14).take 3 = ["קטן", "מה", "מעשיו"] ∧
     (words.drop 20).take 4 = ["איש", "תם", "יושב", "אוהלים"] ∧
     (words.drop 24).take 6 = ["והיתה", "בוכה", "עד", "שנשרו", "ריסי", "עיניה"]) ∧
    (accounts536 false = («jacob»,"dwelling in tents") ∧ (accounts536 true).1 ≠ (accounts536 false).1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeahAsksAboutTheBrothers
