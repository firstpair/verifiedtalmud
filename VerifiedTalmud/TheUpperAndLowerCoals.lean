import VerifiedTalmud.Catalog
/-! 20a:10. In the joint explanation reported here, the dispute over destructive kindling affects the modeled result precisely with both the purpose of extinguishing above and the purpose of kindling below. Other cases lie outside this model. In the smith example connected with Rabbi Yoḥanan, fixing the purpose concerning the upper coals leaves room for two descriptions exactly if extinguishing above was intended. -/
namespace Talmud.TheUpperAndLowerCoals
open Catalog

def words : List String := ["רבי", "אלעזר", "ורבי", "חנינא", "דאמרי", "תרווייהו", "כגון", "שנתכוין", "לכבות", "העליונות", "כדי", "להבעיר", "את", "התחתונות", "דתנא", "קמא", "קסבר", "מקלקל", "בהבערה", "פטור", "ורבי", "אליעזר", "ברבי", "צדוק", "אמר", "חייב", "וכן", "אמר", "רבי", "יוחנן", "בנפח", "שנו", "אמר", "רבי", "יוחנן", "עד", "כאן", "לא", "נתגלתה", "טעמא", "של", "הלכה", "זו"]

def motive (upper lower : Bool) := upper && lower
def disputed (upper lower liableForDamage : Bool) := motive upper lower && liableForDamage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (u l : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 7 = ["שנתכוין", "לכבות", "העליונות", "כדי", "להבעיר", "את", "התחתונות"] ∧
     (words.drop 17).take 3 = ["מקלקל", "בהבערה", "פטור"]) ∧
    (disputed u l true ≠ disputed u l false ↔ u = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases l <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 6 = ["וכן", "אמר", "רבי", "יוחנן", "בנפח", "שנו"]) ∧
    (motive u true ≠ motive u false ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TheUpperAndLowerCoals
