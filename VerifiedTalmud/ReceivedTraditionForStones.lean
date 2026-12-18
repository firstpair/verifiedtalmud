import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3a:19–20. The questioner is Rav Aḥa, identified in the text as the son of Rav Avya. The flag records a received tradition. The reply gives the same basis for both terms. -/
namespace Talmud.ReceivedTraditionForStones
open Catalog

def paragraph19 : List String := ["איכא", "דאמרי", "אמר", "ליה", "רב", "אחא", "בריה", "דרב", "אויא", "לרב", "אשי", "ממאי", "דהאי", "כפיסין", "ארחי", "נינהו", "והאי", "טפח", "יתירא", "לביני", "אורבי", "דילמא", "מאי", "כפיסין", "אבני", "דלא", "משפיין", "והאי", "טפח", "יתירא", "למורשא", "דקרנתא", "כדקאמרינן", "גויל", "אבני", "דלא", "משפיין", "גזית", "אבני", "דמשפיין", "והאי", "טפח", "יתירא", "למורשא", "דקרנתא"]
def paragraph20 : List String := ["אמר", "ליה", "וליטעמיך", "גויל", "אבני", "דלא", "משפיין", "מנלן", "אלא", "גמרא", "גמירי", "לה", "הכא", "נמי", "גמרא", "גמירי", "לה"]

def words : List String := paragraph19 ++ paragraph20
abbrev questionersFather : Person := «rav-avya»
abbrev known (tradition : Bool) := tradition

def inPassage (p : Person) : Bool :=
  if p = «rav-avya» then decide ((words.drop 7).take 2 = ["דרב", "אויא"]) else
  if p = «rav-ashi» then decide ((words.drop 9).take 2 = ["לרב", "אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-aha-b-rav-avya» then decide ((paragraph19.drop 4).take 5 = ["רב", "אחא", "בריה", "דרב", "אויא"]) else
  false

theorem textualCase :
    (participant «rav-aha-b-rav-avya» = true) ∧
    ((inPassage «rav-avya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 2).take 9 = ["אמר", "ליה", "רב", "אחא", "בריה", "דרב", "אויא", "לרב", "אשי"]) ∧
    (questionersFather = «rav-avya»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (participant «rav-aha-b-rav-avya» = true) ∧
    ((inPassage «rav-avya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 48).take 14 = ["גויל", "אבני", "דלא", "משפיין", "מנלן", "אלא", "גמרא", "גמירי", "לה", "הכא", "נמי", "גמרא", "גמירי", "לה"]) ∧
    (known a = known b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ReceivedTraditionForStones
