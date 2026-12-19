import VerifiedTalmud.Catalog
/-! 110a:3. Protest. Friend’s friend. -/
namespace Talmud.AdmonProtest
open Catalog

def words : List String := ["כי", "פליגי", "באתרא", "דכתבי", "שטרא", "והדר", "יהבי", "זוזי", "אדמון", "סבר", "איבעי", "ליה", "למימסר", "מודעא", "ורבנן", "סברי", "חברך", "חברא", "אית", "ליה", "וחברא", "דחברך", "חברא", "אית", "ליה:"]

abbrev protest5048 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((words.drop 8).take 1 = ["אדמון"]) else
  false

theorem textualCase  :
    (inPassage «admon» = true ∧
     (words.drop 8).take 6 = ["אדמון", "סבר", "איבעי", "ליה", "למימסר", "מודעא"]) ∧
    (protest5048 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «admon» = true ∧
     (words.drop 16).take 4 = ["חברך", "חברא", "אית", "ליה"]) ∧
    (protest5048 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdmonProtest
