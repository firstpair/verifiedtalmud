import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30a:10, 30a:19. Contrast Rabbi Yoḥanan’s bare result with Reish Lakish’s named votes. The third wording satisfies both aims. The first list prints Eliezer in parentheses and the explanation reads Elazar. These are textual attributions of the same proposal. Contrast the assumption that the parties remained with Rabbi Neḥemya’s account of sending them out for deliberation. An explicit reference to witnesses in another baraita is treated separately in the discussion of Rabbi Natan. -/
namespace Talmud.DisclosingTheDivisionAndRecallingTheParties
open Catalog

def paragraph10 : List String := ["שנים", "אומרים", "זכאי", "כו':", "מיכתב", "היכי", "כתבי"]
def paragraph19 : List String := ["גמרו", "את", "הדבר", "היו", "מכניסין", "כו':", "למאן", "אילימא", "לבעלי", "דינין", "התם", "קיימי", "אלא", "לעדים"]
def context30ap11 : List String := ["ר'", "יוחנן", "אמר", "זכאי", "ריש", "לקיש", "אמר", "פלוני", "ופלוני", "מזכין", "(ופלוני", "ופלוני", "מחייבין)", "רבי", "(אליעזר)", "אמר", "מדבריהן", "נזדכה", "פלוני"]
def context30ap18 : List String := ["ור'", "אלעזר", "אית", "ליה", "דמר", "ואית", "ליה", "דמר", "הלכך", "כתבי", "הכי", "מדבריהם", "נזדכה", "פלוני:"]
def context30ap22 : List String := ["לא", "לעולם", "לבעלי", "דינין", "ורבי", "נחמיה", "היא", "דתניא", "רבי", "נחמיה", "אומר", "כך", "היה", "מנהגן", "של", "נקיי", "הדעת", "שבירושלים", "מכניסין", "לבעלי", "דינין", "ושומעין", "דבריהן", "ומכניסין", "את", "העדים", "ושומעין", "דבריהם", "ומוציאין", "אותן", "לחוץ", "ונושאין", "ונותנין", "בדבר", "(גמרו", "את", "הדבר", "מכניסין", "אותן", "כו')"]
def context30ap23 : List String := ["והתניא", "גמרו", "את", "הדבר", "מכניסין", "את", "העדים", "ההיא", "דלא", "כרבי", "נתן"]
def words : List String := paragraph10 ++ paragraph19

def satisfiesBoth (signals namesVotes : Bool) := signals && !namesVotes
def couldReturn (removed present : Bool) := removed && !present

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context30ap11.drop 1).take 3 = ["יוחנן", "אמר", "זכאי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context30ap11.drop 4).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-eliezer-verdict-reading» then decide ((context30ap11.drop 13).take 2 = ["רבי", "(אליעזר)"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context30ap18.drop 1).take 3 = ["אלעזר", "אית", "ליה"]) else
  if p = «rabbi-nehemiyah» then decide ((context30ap22.drop 8).take 2 = ["רבי", "נחמיה"]) else
  if p = «rabbi-natan-habavli» then decide ((context30ap23.drop 9).take 2 = ["כרבי", "נתן"]) else
  false

theorem writtenVerdict (s n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-eliezer-verdict-reading» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 3 = ["שנים", "אומרים", "זכאי"] ∧
     (words.drop 4).take 3 = ["מיכתב", "היכי", "כתבי"]) ∧
    (satisfiesBoth s n = true ↔ ((s,n) = (true,false) ∧ (s,n) ≠ (false,false) ∧ (s,n) ≠ (true,true))) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> decide

theorem implicitObject (r : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (context30ap22.drop 28).take 3 = ["ומוציאין", "אותן", "לחוץ"] ∧
     (context30ap23.drop 1).take 6 = ["גמרו", "את", "הדבר", "מכניסין", "את", "העדים"] ∧
     (words.drop 14).take 7 = ["אילימא", "לבעלי", "דינין", "התם", "קיימי", "אלא", "לעדים"]) ∧
    (couldReturn r false ≠ couldReturn r true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DisclosingTheDivisionAndRecallingTheParties
