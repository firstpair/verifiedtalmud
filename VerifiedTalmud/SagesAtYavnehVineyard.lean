import VerifiedTalmud.Catalog
/-! 63b:5. List them in the order of the text. All of them are said to have opened in honor of hospitality. -/
namespace Talmud.SagesAtYavnehVineyard
open Catalog

def words : List String := ["תנו", "רבנן", "כשנכנסו", "רבותינו", "לכרם", "ביבנה", "היו", "שם", "רבי", "יהודה", "ורבי", "יוסי", "ור'", "נחמיה", "ור'", "אליעזר", "בנו", "של", "רבי", "יוסי", "הגלילי", "פתחו", "כולם", "בכבוד", "אכסניא", "ודרשו"]

abbrev present : List Person := [«rabbi-yehudah-b-ilai», «rabbi-yose-b-chalafta», «rabbi-nehemiyah», «rabbi-eliezer-b-r-yose-hagelili»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 1 = ["יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 11).take 1 = ["יוסי"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 13).take 1 = ["נחמיה"]) else
  if p = «rabbi-eliezer-b-r-yose-hagelili» then decide ((words.drop 15).take 6 = ["אליעזר", "בנו", "של", "רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-eliezer-b-r-yose-hagelili» = true ∧
     (words.drop 6).take 6 = ["היו", "שם", "רבי", "יהודה", "ורבי", "יוסי"]) ∧
    (present.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-eliezer-b-r-yose-hagelili» = true ∧
     (words.drop 21).take 5 = ["פתחו", "כולם", "בכבוד", "אכסניא", "ודרשו"]) ∧
    («rabbi-yehudah-b-ilai» ∈ present ∧ «rabbi-yose-b-chalafta» ∈ present ∧ «rabbi-nehemiyah» ∈ present ∧ «rabbi-eliezer-b-r-yose-hagelili» ∈ present) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SagesAtYavnehVineyard
