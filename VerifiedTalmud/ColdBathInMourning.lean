import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13b:3–4. Hold fixed the circumstance supplied in the answer. The case concerns the sons of Rabbi Yose bar Ḥanina. The second flag marks one bereavement following directly on another. The answer confines the case to that circumstance. -/
namespace Talmud.ColdBathInMourning
open Catalog

def paragraph3 : List String := ["לימא", "מסייע", "ליה", "דא\"ר", "אבא", "הכהן", "משום", "רבי", "יוסי", "הכהן", "מעשה", "ומתו", "בניו", "של", "ר'", "יוסי", "בר", "חנינא", "ורחץ", "בצונן", "כל", "שבעה"]
def paragraph4 : List String := ["אמרי", "התם", "בשתכפוהו", "אבליו", "זה", "אחר", "זה", "דתניא", "תכפוהו", "אבליו", "זה", "אחר", "זה", "הכביד", "שערו", "מיקל", "בתער", "ומכבס", "כסותו", "במים", "אמר", "רב", "חסדא", "בתער", "אבל", "לא", "במספרים", "במים", "ולא", "בנתר", "ולא", "בחול", "ולא", "באהל"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayBathe (cold successive : Bool) := cold && successive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba-the-priest» then decide ((words.drop 4).take 2 = ["אבא", "הכהן"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 15).take 3 = ["יוסי", "בר", "חנינא"]) else
  if p = «rav-chisda» then decide ((words.drop 44).take 1 = ["חסדא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-hakohen» then decide ((paragraph3.drop 6).take 4 = ["משום", "רבי", "יוסי", "הכהן"]) else
  false

theorem textualCase (c : Bool) :
    (participant «rabbi-yose-hakohen» = true) ∧
    ((inPassage «rabbi-abba-the-priest» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 18).take 4 = ["ורחץ", "בצונן", "כל", "שבעה"]) ∧
    (mayBathe c true = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c s : Bool) :
    (participant «rabbi-yose-hakohen» = true) ∧
    ((inPassage «rabbi-abba-the-priest» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 24).take 5 = ["בשתכפוהו", "אבליו", "זה", "אחר", "זה"] ∧
     (words.drop 45).take 4 = ["בתער", "אבל", "לא", "במספרים"]) ∧
    (mayBathe c s = true ↔ c = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.ColdBathInMourning
