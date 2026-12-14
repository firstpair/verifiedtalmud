import VerifiedTalmud.Catalog
/-! 44b:10–12. A held-back column of feces brings dropsy and a held-back stream of urine brings jaundice. In this baraita רשב"ג is taken as the (ii) entry, the Usha-generation Nasi. A baraita: meushban is a blemish in the testicles, baal gever one in the member. -/
namespace Talmud.HeldBackColumnAndStream
open Catalog

def paragraph10 : List String := ["תניא", "רשב\"ג", "אומר", "עמוד", "החוזר", "מביא", "אדם", "לידי", "הדרוקן", "סילון", "החוזר", "מביא", "אדם", "לידי", "ירקון", "אמר", "רבה", "בר", "רב", "הונא", "אמר", "רב", "קטינא", "אמר", "ריש", "לקיש", "דם", "רבה", "שחין", "רבה", "שכבת", "זרע", "רבה", "צרעת", "רבה", "צואה", "רבה", "הדרוקן", "רבה", "מי", "רגלים", "רבין", "ירקון", "רבה:"]
def paragraph11 : List String := ["רוח", "קצרית", "באה", "עליו", "מאי", "ניהו", "תנא", "רוח", "בן", "נפלים", "באה", "עליו:"]
def paragraph12 : List String := ["המאושבן", "ובעל", "גבר:", "תנא", "משובן", "בביצים", "ובעל", "גבר", "בגיד", "תנא", "משובן", "זה", "הקיין", "הגרבתן", "זה", "בעל", "קיק", "קיין", "בביצים", "גרבתא", "בגיד"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev disease (heldBack isStream : Bool) : String := if !heldBack then "none" else if isStream then "jaundice" else "dropsy"
abbrev blemish (testicles member : Bool) : String := if testicles then "meushban" else if member then "baal gever" else "none"

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 1 = ["רשב\"ג"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 16).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rav-ketina» then decide ((words.drop 21).take 2 = ["רב", "קטינא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 24).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-ketina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 6 = ["סילון", "החוזר", "מביא", "אדם", "לידי", "ירקון"]) ∧
    (disease true true = "jaundice" ∧ disease true false = "dropsy" ∧ disease false s = "none") := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-ketina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 59).take 6 = ["תנא", "משובן", "בביצים", "ובעל", "גבר", "בגיד"]) ∧
    (blemish true false = "meushban" ∧ blemish false true = "baal gever") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeldBackColumnAndStream
