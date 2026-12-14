import VerifiedTalmud.Catalog
/-! 15b:1–2. The flags mark prayer in the Temple and a finished blessing. Instead of amen the attendant called on the priests, sons of Aaron, to sound the shofar, invoking Him who answered Abraham; amen is the response outside the Temple. The flags mark the Eastern Gate or the Temple Mount and priests to blow. The Sages said the custom was followed only there, so elsewhere it does not apply. -/
namespace Talmud.AmenNotAnsweredOutsideTheTemple
open Catalog

def paragraph1 : List String := ["בימי", "רבי", "חלפתא", "ור'", "חנניא", "בן", "תרדיון", "שעבר", "אחד", "לפני", "התיבה", "וגמר", "את", "הברכה", "כולה", "ולא", "ענו", "אחריו", "אמן", "תקעו", "הכהנים", "ותקעו", "מי", "שענה", "את", "אברהם", "אבינו", "בהר", "המוריה", "הוא", "יענה", "אתכם", "וישמע", "בקול", "צעקתכם", "היום", "הזה", "הריעו", "בני", "אהרן", "הריעו", "מי", "שענה", "את", "אבותינו", "על", "ים", "סוף", "הוא", "יענה", "אתכם", "וישמע", "בקול", "צעקתכם", "היום", "הזה"]
def paragraph2 : List String := ["וכשבא", "דבר", "אצל", "חכמים", "אמרו", "לא", "היינו", "נוהגין", "כן", "אלא", "בשער", "מזרח", "ובהר", "הבית"]

def words : List String := paragraph1 ++ paragraph2
abbrev answersAmen (inTemple finished : Bool) : Bool := finished && !inTemple
abbrev customFits (templeMount priestsPresent : Bool) : Bool := templeMount && priestsPresent

def inPassage (p : Person) : Bool :=
  if p = «abba-halafta» then decide ((words.drop 1).take 2 = ["רבי", "חלפתא"]) else
  if p = «rabbi-hananyah-b-teradyon» then decide ((words.drop 4).take 3 = ["חנניא", "בן", "תרדיון"]) else
  if p = «abraham» then decide ((words.drop 25).take 1 = ["אברהם"]) else
  if p = «aaron» then decide ((words.drop 39).take 1 = ["אהרן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abba-halafta» = true ∧
     inPassage «rabbi-hananyah-b-teradyon» = true ∧
     inPassage «abraham» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 15).take 4 = ["ולא", "ענו", "אחריו", "אמן"]) ∧
    (answersAmen true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    (inPassage «abba-halafta» = true ∧
     inPassage «rabbi-hananyah-b-teradyon» = true ∧
     inPassage «abraham» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 65).take 5 = ["אלא", "בשער", "מזרח", "ובהר", "הבית"]) ∧
    (customFits false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AmenNotAnsweredOutsideTheTemple
