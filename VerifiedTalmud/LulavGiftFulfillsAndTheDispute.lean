import VerifiedTalmud.Catalog
/-! 137b:1–2. It was given for the mitzva; if he could not fulfill with it, the gift would have no point. All agree he fulfills his obligation; the dispute begins only when the recipient sold or ate the etrog. -/
namespace Talmud.LulavGiftFulfillsAndTheDispute
open Catalog

def paragraph1 : List String := ["אי", "מיפק", "לא", "נפיק", "ביה", "למאי", "יהביה", "ניהליה"]
def paragraph2 : List String := ["אלא", "מיפק", "דכולי", "עלמא", "לא", "פליגי", "דנפיק", "ביה", "מכרה", "או", "אכלה", "באנו", "למחלוקת", "רבי", "ורבן", "שמעון", "בן", "גמליאל"]

def words : List String := paragraph1 ++ paragraph2
abbrev giftMakesSense (fulfills givenForMitzvah : Bool) := !givenForMitzvah || fulfills
abbrev disputeArises (fulfilled soldOrAte : Bool) := fulfilled && soldOrAte

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 20).take 2 = ["למחלוקת", "רבי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 22).take 4 = ["ורבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 8 = ["אי", "מיפק", "לא", "נפיק", "ביה", "למאי", "יהביה", "ניהליה"]) ∧
    (giftMakesSense f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 16).take 5 = ["מכרה", "או", "אכלה", "באנו", "למחלוקת"]) ∧
    (disputeArises true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LulavGiftFulfillsAndTheDispute
