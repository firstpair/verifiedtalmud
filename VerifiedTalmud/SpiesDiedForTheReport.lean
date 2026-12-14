import VerifiedTalmud.Catalog
/-! 15a:12–13. The flags mark slander of the land, the blasphemy Rabbi Ḥanina bar Pappa reads into “stronger than we”, and the verse Rabba cites. Without that verse the blasphemy alone could explain the sentence. “They died … for the report of the land” ties the death to the slander itself, so with that verse blasphemy alone no longer explains it. -/
namespace Talmud.SpiesDiedForTheReport
open Catalog

def paragraph12 : List String := ["ממאי", "דלמא", "משום", "דר'", "חנינא", "בר", "פפא", "דאמר", "רבי", "חנינא", "בר", "פפא", "דבר", "גדול", "דברו", "מרגלים", "באותה", "שעה", "דכתיב", "(במדבר", "יג,", "לא)", "כי", "חזק", "הוא", "ממנו", "אל", "תיקרי", "כי", "חזק", "הוא", "ממנו", "אלא", "ממנו", "כביכול", "בעל", "הבית", "אין", "יכול", "להוציא", "כליו", "משם"]
def paragraph13 : List String := ["אלא", "אמר", "רבה", "אמר", "ר\"ל", "אמר", "קרא", "(במדבר", "יד,", "לז)", "וימותו", "האנשים", "מוציאי", "דבת", "הארץ", "רעה", "על", "דבת", "הארץ", "שהוציאו"]

def words : List String := paragraph12 ++ paragraph13
abbrev sealedBy (slander blasphemy rabbahReading : Bool) := if rabbahReading then slander else slander || blasphemy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 8).take 4 = ["רבי", "חנינא", "בר", "פפא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 43).take 2 = ["אמר", "רבה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 46).take 1 = ["ר\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 6 = ["דבר", "גדול", "דברו", "מרגלים", "באותה", "שעה"]) ∧
    (sealedBy false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 58).take 4 = ["על", "דבת", "הארץ", "שהוציאו"]) ∧
    (sealedBy false true true = false ∧ sealedBy true b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SpiesDiedForTheReport
