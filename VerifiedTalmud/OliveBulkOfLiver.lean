import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 46a:8–9. True records dipping it and false throwing it away, as Rav Yosef reports. The flags record an olive-bulk at the gallbladder and at the place from which the liver lives. -/
namespace Talmud.OliveBulkOfLiver
open Catalog

def paragraph8 : List String := ["אמר", "רב", "יוסף", "לא", "קשיא", "הא", "ר'", "חייא", "הא", "ר\"ש", "בר", "רבי", "כי", "הא", "דר'", "חייא", "זריק", "לה", "ור\"ש", "בר", "רבי", "מטביל", "לה", "וסימניך", "עשירין", "מקמצין"]
def paragraph9 : List String := ["ההוא", "פולמוסא", "דאתא", "לפומבדיתא", "ערקו", "רבה", "ורב", "יוסף", "פגע", "בהו", "ר'", "זירא", "אמר", "להו", "ערוקאי", "כזית", "שאמרו", "במקום", "מרה", "רב", "אדא", "בר", "אהבה", "אמר", "במקום", "שהיא", "חיה", "אמר", "רב", "פפא", "הלכך", "בעינן", "כזית", "במקום", "מרה", "ובעינן", "כזית", "במקום", "שהיא", "חיה"]

def words : List String := paragraph8 ++ paragraph9
abbrev dips (p : Person) : Option Bool := if p = «rabbi-chiyya» then some false else if p = «rabbi-shimon-b-rabbi» then some true else none
abbrev kosher (atGall atVital : Bool) := atGall && atVital

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 7).take 1 = ["חייא"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 10).take 2 = ["בר", "רבי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 31).take 3 = ["רבה", "ורב", "יוסף"]) else
  if p = «rav-zera» then decide ((words.drop 37).take 1 = ["זירא"]) else
  if p = «rav-pappa» then decide ((words.drop 55).take 1 = ["פפא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((paragraph9.drop 19).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase  :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 15).take 3 = ["חייא", "זריק", "לה"] ∧
     (words.drop 19).take 4 = ["בר", "רבי", "מטביל", "לה"]) ∧
    (dips «rabbi-chiyya» = some false ∧ dips «rabbi-shimon-b-rabbi» = some true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g v : Bool) :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 57).take 9 = ["בעינן", "כזית", "במקום", "מרה", "ובעינן", "כזית", "במקום", "שהיא", "חיה"]) ∧
    (kosher g v = true ↔ g = true ∧ v = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> cases v <;> decide

end Talmud.OliveBulkOfLiver
