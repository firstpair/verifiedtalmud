import VerifiedTalmud.Catalog
/-! 57a:7–10. The first flag says he sprinkles onto the curtain itself, the second that drops reached it anyway. He sprinkles opposite it, yet Rabbi Elazar ben Rabbi Yose saw drops of blood on the curtain in Rome. The first flag says the drops were in the prescribed order, the second that drops were seen. Drops in order came from the Yom Kippur bull and goat, drops out of order from the bull for a communal error and the goats for idolatry; the two reports differ only in this. -/
namespace Talmud.BloodDropsOnTheCurtainInRome
open Catalog

def paragraph7 : List String := ["תנא", "כשהוא", "מזה", "אינו", "מזה", "על", "הפרוכת", "אלא", "כנגד", "הפרוכת", "אמר", "ר'", "אלעזר", "בר'", "יוסי", "אני", "ראיתיה", "ברומי", "והיו", "עליה", "כמה", "טיפי", "דמים", "של", "פר", "ושעיר", "של", "יום", "הכפורים"]
def paragraph8 : List String := ["ודילמא", "דפר", "העלם", "דבר", "של", "צבור", "ושעירי", "ע\"ז", "הוו"]
def paragraph9 : List String := ["דחזא", "דעבידי", "כסדרן", "ותנן", "נמי", "גבי", "פר", "העלם", "דבר", "של", "צבור", "כי", "האי", "גוונא", "כשהוא", "מזה", "לא", "היו", "נוגעין", "בפרוכת", "ואם", "נגעו", "נגעו"]
def paragraph10 : List String := ["אמר", "רבי", "אלעזר", "ברבי", "יוסי", "אני", "ראיתיה", "ברומי", "והיו", "עליה", "כמה", "טיפי", "דמים", "של", "פר", "העלם", "דבר", "של", "צבור", "ושעירי", "ע\"ז", "ודילמא", "דפר", "ושעיר", "של", "יום", "הכפורים", "נינהו", "דחזנהו", "דעבידי", "שלא", "כסדרן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev source (inOrder sawDrops : Bool) : String := if !sawDrops then "none" else if inOrder then "Yom Kippur" else "communal bull"
abbrev onCurtain (sprinkledOn splashed : Bool) : Bool := sprinkledOn || splashed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 11).take 4 = ["ר'", "אלעזר", "בר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 1).take 9 = ["כשהוא", "מזה", "אינו", "מזה", "על", "הפרוכת", "אלא", "כנגד", "הפרוכת"]) ∧
    (onCurtain false true = true ∧ onCurtain false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 38).take 3 = ["דחזא", "דעבידי", "כסדרן"]) ∧
    (source true true = "Yom Kippur" ∧ source false true = "communal bull" ∧ source true true ≠ source false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodDropsOnTheCurtainInRome
