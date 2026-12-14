import VerifiedTalmud.Catalog
/-! 39b:7–9. The record stores what the paragraph says of the two sages named in full. Rav Naḥman, who also ate, appears as an abbreviation. Rava suggests the teaching speaks only of the two days of Rosh HaShana in the Diaspora. The paragraph then objects to this reading from the wording. -/
namespace Talmud.DeerAtTheExilarchsHouse
open Catalog

def paragraph7 : List String := ["ההוא", "בר", "טביא", "דאתא", "לבי.", "ריש", "גלותא", "דאתציד", "ביו\"ט", "ראשון", "של", "גליות", "ואשתחיט", "ביו\"ט", "שני"]
def paragraph8 : List String := ["ר\"נ", "ורב", "חסדא", "אכלו", "רב", "ששת", "לא", "אכל", "אמר", "ר\"נ", "מאי", "אעביד", "ליה", "לרב", "ששת", "דלא", "אכיל", "בישרא", "דטביא", "א\"ל", "רב", "ששת", "והיכי", "איכול", "דתני", "איסי", "ואמרי", "לה", "איסי", "תני", "וכן", "היה", "ר'", "יוסי", "אוסר", "שני", "ימים", "טובים", "של", "גליות"]
def paragraph9 : List String := ["אמר", "רבא", "ומאי", "קושיא", "דילמא", "ה\"ק", "וכן", "היה", "ר'", "יוסי", "אוסר", "בשני", "יו\"ט", "של", "ר\"ה", "בגולה", "א\"ה", "של", "גליות", "בגולה", "מיבעי", "ליה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev ate (p : Person) : Option Bool := if p = «rav-chisda» then some true else if p = «rav-sheshet» then some false else none
abbrev yoseForbids (roshHashana diaspora : Bool) := roshHashana && diaspora

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 16).take 3 = ["ורב", "חסדא", "אכלו"]) else
  if p = «rav-sheshet» then decide ((words.drop 19).take 4 = ["רב", "ששת", "לא", "אכל"]) else
  if p = «rava» then decide ((words.drop 55).take 4 = ["אמר", "רבא", "ומאי", "קושיא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["ההוא", "בר", "טביא"] ∧
     (words.drop 16).take 7 = ["ורב", "חסדא", "אכלו", "רב", "ששת", "לא", "אכל"]) ∧
    (ate «rav-chisda» = some true ∧ ate «rav-sheshet» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 55).take 4 = ["אמר", "רבא", "ומאי", "קושיא"]) ∧
    (yoseForbids true true = true ∧ yoseForbids false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DeerAtTheExilarchsHouse
