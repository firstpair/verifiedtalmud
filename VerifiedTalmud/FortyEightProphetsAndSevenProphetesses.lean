import VerifiedTalmud.Catalog
/-! 14a:4–5. Forty-eight prophets and seven prophetesses, fifty-five in all. If song is said for going from slavery to freedom, all the more so from death to life. -/
namespace Talmud.FortyEightProphetsAndSevenProphetesses
open Catalog

def paragraph4 : List String := ["ת\"ר", "ארבעים", "ושמונה", "נביאים", "ושבע", "נביאות", "נתנבאו", "להם", "לישראל", "ולא", "פחתו", "ולא", "הותירו", "על", "מה", "שכתוב", "בתורה", "חוץ", "ממקרא", "מגילה"]
def paragraph5 : List String := ["מאי", "דרוש", "אמר", "רבי", "חייא", "בר", "אבין", "אמר", "רבי", "יהושע", "בן", "קרחה", "ומה", "מעבדות", "לחירות", "אמרי'", "שירה", "ממיתה", "לחיים", "לא", "כל", "שכן"]

def words : List String := paragraph4 ++ paragraph5
abbrev prophets (men women : Nat) : Nat := men + women
abbrev saysSong (slaveryToFreedom deathToLife : Bool) := slaveryToFreedom || deathToLife

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 24).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 29).take 3 = ["יהושע", "בן", "קרחה"]) else
  false

theorem textualCase (m w : Nat) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 1).take 5 = ["ארבעים", "ושמונה", "נביאים", "ושבע", "נביאות"]) ∧
    (m = 48 → w = 7 → prophets m w = 55) := by
  refine ⟨by decide, ?_⟩
  unfold prophets
  omega

theorem consequence  :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 37).take 5 = ["ממיתה", "לחיים", "לא", "כל", "שכן"]) ∧
    (saysSong false true = true ∧ saysSong true false = true ∧ saysSong false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FortyEightProphetsAndSevenProphetesses
