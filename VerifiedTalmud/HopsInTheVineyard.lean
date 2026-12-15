import VerifiedTalmud.Catalog
/-! 139a:19–20. View 0 is Rav, who announced that whoever wishes may sow hops in a vineyard; view 1 is Rav Amram Ḥasida, who administered lashes for it. The flag marks hops in a vineyard. The first flag marks a gentile, the second a child. A Jewish child would grow used to it and a gentile adult might be mistaken for a Jew, so only a gentile child fits. -/
namespace Talmud.HopsInTheVineyard
open Catalog

def paragraph19 : List String := ["מכריז", "רב", "האי", "מאן", "דבעי", "למיזרע", "כשותא", "בכרמא", "ליזרע", "רב", "עמרם", "חסידא", "מנגיד", "עילויה"]
def paragraph20 : List String := ["רב", "משרשיא", "יהיב", "ליה", "פרוטה", "לתינוק", "נכרי", "וזרע", "ליה", "וליתן", "ליה", "לתינוק", "ישראל", "אתי", "למיסרך", "וליתן", "ליה", "לגדול", "נכרי", "אתי", "לאיחלופי", "בישראל"]

def words : List String := paragraph19 ++ paragraph20
abbrev sowAllowed (view : Nat) (hopsInVineyard : Bool) : Bool := decide (view = 0) || !hopsInVineyard
abbrev fitSower (gentile child : Bool) : Bool := gentile && child

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["מכריז", "רב"]) else
  if p = «rav-amram-the-pious» then decide ((words.drop 9).take 3 = ["רב", "עמרם", "חסידא"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 14).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-amram-the-pious» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 0).take 9 = ["מכריז", "רב", "האי", "מאן", "דבעי", "למיזרע", "כשותא", "בכרמא", "ליזרע"]) ∧
    ((sowAllowed 0 h, sowAllowed 1 h) = (true, !h)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-amram-the-pious» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 16).take 5 = ["יהיב", "ליה", "פרוטה", "לתינוק", "נכרי"]) ∧
    (fitSower true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HopsInTheVineyard
