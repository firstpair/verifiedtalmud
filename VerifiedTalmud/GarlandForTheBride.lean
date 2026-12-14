import VerifiedTalmud.Catalog
/-! 7a:16–17. It is rabbinic, from the decree in the war of Vespasian, though Rav Ḥisda found a fine verse for it. The ban is modeled on the High Priest and so applies to men, not women. -/
namespace Talmud.GarlandForTheBride
open Catalog

def paragraph16 : List String := ["אדהכי", "אתא", "רב", "הונא", "אשכחינהו", "דהוי", "יתבי", "א\"ל", "האלהים", "מדרבנן", "אלא", "חסדא", "שמך", "וחסדאין", "מילך"]
def paragraph17 : List String := ["רבינא", "אשכחיה", "למר", "בר", "רב", "אשי", "דהוה", "גדיל", "כלילא", "לברתיה", "א\"ל", "לא", "סבר", "לה", "מר", "הסר", "המצנפת", "והרם", "העטרה", "א\"ל", "דומיא", "דכ\"ג", "בגברי", "אבל", "בנשי", "לא"]

def words : List String := paragraph16 ++ paragraph17
abbrev garlandBanned (isMan likeHighPriest : Bool) := isMan && likeHighPriest
abbrev rabbinicBan (verseCited decreeOfWar : Bool) := decreeOfWar

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 2 = ["רב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 11).take 1 = ["חסדא"]) else
  if p = «ravina-(i)» then decide ((words.drop 15).take 1 = ["רבינא"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 17).take 4 = ["למר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 8).take 2 = ["האלהים", "מדרבנן"]) ∧
    (rabbinicBan v true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 35).take 6 = ["דומיא", "דכ\"ג", "בגברי", "אבל", "בנשי", "לא"]) ∧
    (garlandBanned false h = false ∧ garlandBanned true true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.GarlandForTheBride
