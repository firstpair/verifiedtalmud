import VerifiedTalmud.Catalog
/-! 106a:15–16. The first flag says the act is the idol’s usual worship, the second that it is a slaughter. Slaughter is liable even when it is not the idol’s usual worship. The source ר"א is left unnamed. The number counts lessons drawn from the verse. Rabba reads both “they shall not slaughter” and “no more”, so it yields two lessons rather than one. -/
namespace Talmud.ReadingLiveAndReadingNoMore
open Catalog

def paragraph15 : List String := ["האי", "מיבעי", "ליה", "לכדר\"א", "דאמר", "מנין", "לזובח", "בהמה", "למרקוליס", "שהוא", "חייב", "דכתיב", "ולא", "יזבחו", "עוד", "את", "זבחיהם", "אם", "אינו", "ענין", "לכדרכה", "דכתיב", "(דברים", "יב,", "ל)", "איכה", "יעבדו", "תנהו", "ענין", "לשלא", "כדרכה"]
def paragraph16 : List String := ["אמר", "רבה", "קרי", "ביה", "ולא", "יזבחו", "וקרי", "ביה", "ולא", "עוד"]

def words : List String := paragraph15 ++ paragraph16
abbrev liableForIdolSlaughter (usualWorship slaughtered : Bool) : Bool := usualWorship || slaughtered
abbrev lessons (readsSplit : Bool) (base : Nat) : Nat := if readsSplit then base + 1 else base

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 32).take 1 = ["רבה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 6).take 5 = ["לזובח", "בהמה", "למרקוליס", "שהוא", "חייב"]) ∧
    (liableForIdolSlaughter a b = false ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 33).take 8 = ["קרי", "ביה", "ולא", "יזבחו", "וקרי", "ביה", "ולא", "עוד"]) ∧
    (lessons true 1 = 2 ∧ lessons false 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReadingLiveAndReadingNoMore
