import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 60b:3. Count one fault for building the forbidden altar and one more for offering on it. Ravina, who reports Mareimar’s words, is not linked because of namesakes. Fulfilling it without seeking release adds the second fault. -/
namespace Talmud.VowerAndAltar
open Catalog

def words : List String := ["אמר", "רבינא", "אמר", "לי", "מרימר", "הכי", "אמר", "אבוך", "משמיה", "דרב", "[יוסף]", "כמאן", "אזלא", "שמעתיה", "דרב", "ירמיה", "בר", "אבא", "כרבי", "נתן", "דתניא", "רבי", "נתן", "אומר", "כל", "הנודר", "כאילו", "בנה", "במה", "והמקיימו", "כאילו", "מקטיר", "עליה:"]

abbrev fault (vowed fulfilled : Bool) : Nat := (if vowed then 1 else 0) + (if vowed && fulfilled then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «mareimar» then decide ((words.drop 4).take 1 = ["מרימר"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 14).take 4 = ["דרב", "ירמיה", "בר", "אבא"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 21).take 3 = ["רבי", "נתן", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «mareimar» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 24).take 5 = ["כל", "הנודר", "כאילו", "בנה", "במה"]) ∧
    (fault true false = 1 ∧ fault false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mareimar» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 29).take 4 = ["והמקיימו", "כאילו", "מקטיר", "עליה:"]) ∧
    (fault true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VowerAndAltar
