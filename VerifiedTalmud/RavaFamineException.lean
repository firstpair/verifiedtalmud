import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 73b:6–7. Restrict to the two stages of collection from the market. The exception matters once the child has been taken in. Keep the surrounding circumstances fixed and vary collection alone. -/
namespace Talmud.RavaFamineException
open Catalog

def paragraph6 : List String := ["אלא", "כי", "אתמר", "דרבא", "אהא", "דאמר", "רב", "יהודה", "אמר", "רבי", "אבא", "אמר", "רבי", "יהודה", "בר", "זבדי", "אמר", "רב", "כל", "זמן", "שבשוק", "אביו", "ואמו", "נאמנים", "עליו", "נאסף", "מן", "השוק", "אין", "נאמנים", "עליו"]
def paragraph7 : List String := ["מאי", "טעמא", "אמר", "רבא", "הואיל", "ויצא", "עליו", "שם", "אסופי", "ואמר", "רבא", "ובשני", "רעבון", "אע\"פ", "שנאסף", "מן", "השוק", "אביו", "ואמו", "נאמנים", "עליו"]

def words : List String := paragraph6 ++ paragraph7
abbrev credited (collected famine : Bool) := collected = false ∨ famine = true

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 16).take 2 = ["אמר", "רב"]) else
  if p = «rava» then decide ((words.drop 34).take 1 = ["רבא"]) else
  if p = «rabbi-abba» then decide ((words.drop 9).take 2 = ["רבי", "אבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «judah-bar-zavdi» then decide ((paragraph6.drop 12).take 4 = ["רבי", "יהודה", "בר", "זבדי"]) else
  false

theorem textualCase (c : Bool) :
    (participant «judah-bar-zavdi» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 25).take 6 = ["נאסף", "מן", "השוק", "אין", "נאמנים", "עליו"] ∧
     (words.drop 42).take 2 = ["ובשני", "רעבון"] ∧
     (words.drop 21).take 4 = ["אביו", "ואמו", "נאמנים", "עליו"]) ∧
    ((credited c true ∧ ¬ credited c false) ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f : Bool) :
    (participant «judah-bar-zavdi» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 18).take 3 = ["כל", "זמן", "שבשוק"] ∧
     (words.drop 44).take 4 = ["אע\"פ", "שנאסף", "מן", "השוק"]) ∧
    ((credited true f ↔ credited false f) ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RavaFamineException
