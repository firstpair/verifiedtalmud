import VerifiedTalmud.Catalog
/-! 41b:15–16. Read the abbreviation as Elazar following the aligned edition. Combine his possession condition with Abbahu’s specification of the wording. Model this particular concern only. The next question is anonymous. Compare absence of an existing offering with the possibility of a private Nazirite vow. Possibility does not establish that a vow was made. -/
namespace Talmud.TheSubstituteAndThePrivateVow
open Catalog

def paragraph15 : List String := ["לשם", "תמורה:", "אמר", "ר\"א", "לא", "שנו", "אלא", "שאין", "לו", "זבח", "בתוך", "ביתו", "אבל", "יש", "לו", "זבח", "בתוך", "ביתו", "אימא", "אמורי", "אמיר", "ביה", "והא", "לא", "קאמר", "לשם", "תמורת", "זבחי", "א\"ר", "אבהו", "באומר", "לשם", "תמורת", "זבחי:"]
def paragraph16 : List String := ["זה", "הכלל:", "לאתויי", "מאי", "לאתויי", "עולת", "נזיר", "דמהו", "דתימא", "הא", "לא", "נדר", "אימר", "נדר", "בצינעא"]

def words : List String := paragraph15 ++ paragraph16
abbrev substitute1248 (hasOffering saysMine : Bool) := hasOffering && saysMine
abbrev possibleVow1248 (publicVow privatePossible : Bool) := publicVow || privatePossible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 1 = ["ר\"א"]) else
  if p = «rabbi-abahu» then decide ((words.drop 28).take 2 = ["א\"ר", "אבהו"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 2).take 10 = ["אמר", "ר\"א", "לא", "שנו", "אלא", "שאין", "לו", "זבח", "בתוך", "ביתו"] ∧
     (words.drop 28).take 6 = ["א\"ר", "אבהו", "באומר", "לשם", "תמורת", "זבחי:"]) ∧
    (substitute1248 h true = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 38).take 3 = ["לאתויי", "עולת", "נזיר"] ∧
     (words.drop 46).take 3 = ["אימר", "נדר", "בצינעא"]) ∧
    (possibleVow1248 false p ≠ substitute1248 false true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheSubstituteAndThePrivateVow
