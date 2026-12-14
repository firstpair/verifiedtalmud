import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 98b:10. Record the attribution of the first explanation. Count the upper and the lower retinue once each. -/
namespace Talmud.EveryManOfMight
open Catalog

def words : List String := ["מאי", "ראיתי", "כל", "גבר", "אמר", "רבא", "בר", "יצחק", "אמר", "רב", "מי", "שכל", "גבורה", "שלו", "ומאי", "ונהפכו", "כל", "פנים", "לירקון", "אמר", "רבי", "יוחנן", "פמליא", "של", "מעלה", "ופמליא", "של", "מטה", "בשעה", "שאמר", "הקב\"ה", "הללו", "מעשה", "ידי", "והללו", "מעשה", "ידי", "היאך", "אאבד", "אלו", "מפני", "אלו"]

abbrev source (p : Person) : Option Person := if p = «rava-b-yitzhak» then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «rava-b-yitzhak» then decide ((words.drop 5).take 3 = ["רבא", "בר", "יצחק"]) else
  if p = «rav» then decide ((words.drop 8).take 3 = ["אמר", "רב", "מי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rava-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 4 = ["מי", "שכל", "גבורה", "שלו"]) ∧
    (source «rava-b-yitzhak» = some «rav» ∧ source «rabbi-yochanan-b-napacha» = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u l : Nat) :
    (inPassage «rava-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 6 = ["פמליא", "של", "מעלה", "ופמליא", "של", "מטה"]) ∧
    (u = 1 → l = 1 → u + l = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EveryManOfMight
