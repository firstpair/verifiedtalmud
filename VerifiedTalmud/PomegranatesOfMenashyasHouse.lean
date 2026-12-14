import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 144b:1–2. The first flag marks a fruit people squeeze for its juice, as the house of Menashya bar Menaḥem squeezed pomegranates; the second marks squeezing at the outset rather than juice that flowed by itself. They are not fruits that are squeezed, so the second flag no longer matters. Rabbi Yehuda, written with an abbreviated title in this paragraph, is not identified here. -/
namespace Talmud.PomegranatesOfMenashyasHouse
open Catalog

def paragraph1 : List String := ["בפגעין", "ובפרישין", "ובעוזרדין", "אבל", "לא", "ברמונים", "ושל", "בית", "מנשיא", "בר", "מנחם", "היו", "סוחטין", "ברמונים"]
def paragraph2 : List String := ["וממאי", "דרבנן", "היא", "דילמא", "ר'", "יהודה", "היא", "ותהוי", "נמי", "ר'", "יהודה", "אימר", "דשמעת", "ליה", "לר'", "יהודה", "יצאו", "מעצמן", "סוחטין", "לכתחילה", "מי", "שמעת", "ליה", "אלא", "מאי", "אית", "לך", "למימר", "כיון", "דלאו", "בני", "סחיטה", "נינהו", "אפילו", "לכתחילה", "אפילו", "תימא", "רבנן", "כיון", "דלאו", "בני", "סחיטה", "נינהו", "אפילו", "לכתחילה", "ש\"מ", "רבנן", "היא", "ש\"מ"]

def words : List String := paragraph1 ++ paragraph2
abbrev maySqueeze (squeezedForJuice squeezingInitially : Bool) := !squeezedForJuice || !squeezingInitially

def inPassage (p : Person) : Bool :=
  if p = «menashya-b-menahem» then decide ((words.drop 8).take 3 = ["מנשיא", "בר", "מנחם"]) else
  false

theorem textualCase  :
    (inPassage «menashya-b-menahem» = true ∧
     (words.drop 3).take 11 = ["אבל", "לא", "ברמונים", "ושל", "בית", "מנשיא", "בר", "מנחם", "היו", "סוחטין", "ברמונים"]) ∧
    (maySqueeze true true = false ∧ maySqueeze false true = true ∧ maySqueeze true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «menashya-b-menahem» = true ∧
     (words.drop 42).take 7 = ["כיון", "דלאו", "בני", "סחיטה", "נינהו", "אפילו", "לכתחילה"]) ∧
    (maySqueeze false s = true ∧ maySqueeze true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PomegranatesOfMenashyasHouse
