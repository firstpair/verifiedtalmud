import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 16a:10–12. The paragraph does not say which disputant held which view. Each takes exactly one. Assume the three stages occur in the order of ordinary procedure, standing in court, then the writ, then the days of announcement. -/
namespace Talmud.TrustUntilWhen
open Catalog

def paragraph10 : List String := ["יהבה", "נהליה", "במתנה", "פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "מתנה", "כירושה", "דהא", "ממילא", "וחד", "אמר", "מתנה", "כמכר", "דאי", "לאו", "דטרח", "וארצי", "קמיה", "לא", "הוי", "יהיב", "ליה", "מתנה", "להכי", "טרח", "וארצי", "קמיה", "כי", "היכי", "דליקום", "בהמנותיה"]
def paragraph11 : List String := ["ועד", "אימת", "ניחא", "ליה", "דליקום", "בהמנותיה", "אמר", "רב", "הונא", "עד", "שעת", "העמדה", "בדין"]
def paragraph12 : List String := ["חייא", "בר", "רב", "אמר", "עד", "דמטא", "אדרכתא", "לידיה", "רב", "פפא", "אמר", "עד", "דמתחלן", "יומי", "אכרזתא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev fits (a b : Bool) := a != b

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 44).take 1 = ["הונא"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 49).take 3 = ["חייא", "בר", "רב"]) else
  if p = «rav-pappa» then decide ((words.drop 58).take 1 = ["פפא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((paragraph10.drop 5).take 2 = ["רב", "אחא"]) else
  if p = «ravina-(i)» then decide ((paragraph10.drop 7).take 1 = ["ורבינא"]) else
  false

theorem textualCase (a b : Bool) :
    (participant «rav-aha» = true ∧
     participant «ravina-(i)» = true) ∧
    ((inPassage «rav-huna» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 8).take 4 = ["חד", "אמר", "מתנה", "כירושה"] ∧
     (words.drop 14).take 4 = ["וחד", "אמר", "מתנה", "כמכר"]) ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b c : Nat) :
    (participant «rav-aha» = true ∧
     participant «ravina-(i)» = true) ∧
    ((inPassage «rav-huna» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 45).take 4 = ["עד", "שעת", "העמדה", "בדין"] ∧
     (words.drop 53).take 4 = ["עד", "דמטא", "אדרכתא", "לידיה"] ∧
     (words.drop 60).take 4 = ["עד", "דמתחלן", "יומי", "אכרזתא"]) ∧
    (a < b → b < c → a < c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TrustUntilWhen
