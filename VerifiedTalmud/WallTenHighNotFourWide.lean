import VerifiedTalmud.Catalog
/-! 99b:6. The flags mark a wall four handbreadths wide and its being enclosed with a karmelit and made a private domain. The dilemma is about a wall not four wide that was made a private domain. Rav Meyasha, who reports it, is not linked; the catalog’s rabbi-meyasha bears another title. A wall ten high but not four wide is a place of exemption. -/
namespace Talmud.WallTenHighNotFourWide
open Catalog

def words : List String := ["אמר", "רב", "מישא", "בעי", "רבי", "יוחנן", "כותל", "ברה\"ר", "גבוה", "י'", "ואינו", "רחב", "ארבע", "ומוקף", "לכרמלית", "ועשאו", "רה\"י", "וזרק", "ונח", "על", "גביו", "מהו", "מי", "אמרינן", "כיון", "דאינו", "רחב", "ד'", "מקום", "פטור", "הוא", "או", "דילמא", "כיון", "דעשאו", "רה\"י", "כמאן", "דמלי", "דמיא"]

abbrev isDilemma (wide4 madePrivate : Bool) : Bool := !wide4 && madePrivate
abbrev exemptPlace (high10 wide4 : Bool) : Bool := high10 && !wide4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (w m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 5 = ["ואינו", "רחב", "ארבע", "ומוקף", "לכרמלית"]) ∧
    (isDilemma w m = true ↔ w = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases m <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 5 = ["מקום", "פטור", "הוא", "או", "דילמא"]) ∧
    (exemptPlace true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WallTenHighNotFourWide
