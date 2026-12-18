import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 109b:20–21. The first flag marks Rabbi Meir’s view that Onias’ temple served idolatry, the second that the verse speaks of an altar in Egypt. The first flag marks the vow Hezekiah imposed, the second that the princes took it. They kept it, so five cities in Egypt spoke the language of Canaan. -/
namespace Talmud.FiveCitiesSpeakingCanaanite
open Catalog

def paragraph20 : List String := ["אמר", "ליה", "מר", "קשישא", "בריה", "דרב", "חסדא", "לאביי", "ר'", "מאיר", "האי", "קרא", "דרבי", "יהודה", "מאי", "עביד", "ליה"]
def paragraph21 : List String := ["לכדתניא", "לאחר", "מפלתו", "של", "סנחריב", "יצא", "חזקיה", "ומצא", "בני", "מלכים", "שהיו", "יושבין", "בקרונות", "של", "זהב", "הדירן", "שלא", "לעבוד", "עבודת", "כוכבים", "שנאמר", "(ישעיהו", "יט,", "יח)", "ביום", "ההוא", "יהיו", "חמש", "ערים", "בארץ", "מצרים", "מדברות", "שפת", "כנען"]

def words : List String := paragraph20 ++ paragraph21
abbrev needsOtherUse (idolatrousTemple verseAboutEgypt : Bool) := idolatrousTemple && verseAboutEgypt
abbrev forbiddenWorship (vowed princes : Bool) := vowed && princes

def inPassage (p : Person) : Bool :=
  if p = «mar-keshisha-son-of-rav-hisda» then decide ((words.drop 2).take 5 = ["מר", "קשישא", "בריה", "דרב", "חסדא"]) else
  if p = «abaye» then decide ((words.drop 5).take 3 = ["דרב", "חסדא", "לאביי"]) else
  if p = «rabbi-meir» then decide ((words.drop 9).take 3 = ["מאיר", "האי", "קרא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 3 = ["דרבי", "יהודה", "מאי"]) else
  if p = «sennacherib» then decide ((words.drop 19).take 3 = ["מפלתו", "של", "סנחריב"]) else
  if p = «hezekiah» then decide ((words.drop 22).take 2 = ["יצא", "חזקיה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((paragraph21.drop 21).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (i v : Bool) :
    (participant «isaiah» = true) ∧
    ((inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «sennacherib» = true ∧
     inPassage «hezekiah» = true ∧
     (words.drop 10).take 7 = ["האי", "קרא", "דרבי", "יהודה", "מאי", "עביד", "ליה"]) ∧
    (needsOtherUse i v = true ↔ (i = true ∧ v = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> cases v <;> decide

theorem consequence (v p : Bool) :
    (participant «isaiah» = true) ∧
    ((inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «sennacherib» = true ∧
     inPassage «hezekiah» = true ∧
     (words.drop 32).take 5 = ["הדירן", "שלא", "לעבוד", "עבודת", "כוכבים"]) ∧
    (forbiddenWorship v p = true ↔ (v = true ∧ p = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> cases p <;> decide

end Talmud.FiveCitiesSpeakingCanaanite
