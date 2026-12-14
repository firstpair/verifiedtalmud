import VerifiedTalmud.Catalog
/-! 3b:11–12. The first flag marks a gentile share in the mother, the second that a firstborn male is born. A gentile share exempts it from firstborn sanctity. He removed them from their sanctity, which arises only when a firstborn is born with no gentile share. -/
namespace Talmud.HerdsOfRavMariDiedOut
open Catalog

def paragraph11 : List String := ["רב", "מרי", "בר", "רחל", "הויא", "ליה", "ההיא", "חיותא", "הוה", "מקנה", "לאודנייהו", "לעובד", "כוכבים", "ואסר", "להו", "בגיזה", "ועבודה", "ויהיב", "להו", "לכהנים", "וכלאי", "חיותא", "דרב", "מרי", "בר", "רחל"]
def paragraph12 : List String := ["וכי", "מאחר", "דאסר", "להו", "בגיזה", "ועבודה", "ויהיב", "להו", "לכהנים", "אמאי", "מקנה", "להו", "לאודנייהו", "לעובד", "כוכבים", "דלמא", "אתי", "בהו", "לידי", "תקלה", "אי", "הכי", "מאי", "טעמא", "כלו", "חיותא", "דרב", "מרי", "משום", "דמפקע", "להו", "מקדושתייהו"]

def words : List String := paragraph11 ++ paragraph12
abbrev firstbornHoly (gentileShare born : Bool) : Bool := born && !gentileShare

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 0).take 4 = ["רב", "מרי", "בר", "רחל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 8).take 5 = ["הוה", "מקנה", "לאודנייהו", "לעובד", "כוכבים"]) ∧
    (firstbornHoly true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (g b : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 54).take 4 = ["משום", "דמפקע", "להו", "מקדושתייהו"]) ∧
    (firstbornHoly g b = true ↔ b = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases b <;> decide

end Talmud.HerdsOfRavMariDiedOut
