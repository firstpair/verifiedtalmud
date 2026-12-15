import VerifiedTalmud.Catalog
/-! 18b:3–4. The court of seventy-one is modeled as seventy elders plus one presiding. Rav Adda bar Ahava is left unnamed because the catalog cannot yet tell the two Amoraim of that name apart. The flags mark a capital matter and that the defendant is the High Priest. The verse says “a great matter”, not “matters of a great person”, so only a capital case needs the great court. -/
namespace Talmud.GreatMatterNotGreatPerson
open Catalog

def paragraph3 : List String := ["פשיטא", "סלקא", "דעתך", "אמינא", "הואיל", "ותנן", "אין", "דנין", "לא", "את", "השבט", "ולא", "את", "נביא", "השקר", "ולא", "את", "כהן", "גדול", "אלא", "על", "פי", "ב\"ד", "של", "שבעים", "ואחד", "ואמר", "רב", "אדא", "בר", "אהבה", "(שמות", "יח,", "כב)", "כל", "הדבר", "הגדול", "יביאו", "אליך", "דבריו", "של", "גדול", "אימא", "כל", "דבריו", "של", "גדול", "קמ\"ל"]
def paragraph4 : List String := ["ואימא", "הכי", "נמי", "מי", "כתיב", "דברי", "גדול", "הדבר", "הגדול", "כתיב", "דבר", "גדול", "ממש:"]

def words : List String := paragraph3 ++ paragraph4
abbrev courtSize (elders head : Nat) : Nat := elders + head
abbrev needs71 (capital highPriest : Bool) : Bool := capital

theorem textualCase (h : Nat) :
    ((words.drop 24).take 2 = ["שבעים", "ואחד"]) ∧
    (courtSize 70 h = 71 ↔ h = 1) := by
  refine ⟨by decide, ?_⟩
  unfold courtSize
  omega

theorem consequence (h : Bool) :
    ((words.drop 55).take 5 = ["הדבר", "הגדול", "כתיב", "דבר", "גדול"]) ∧
    (needs71 false true = false ∧ needs71 true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.GreatMatterNotGreatPerson
