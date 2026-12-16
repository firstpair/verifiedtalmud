import VerifiedTalmud.Catalog
/-! 63a:7. If Boaz acted on his own, the greeting in Judges supplies another instance. The citation immediately follows the first invitation to hear evidence. The second objection questions whether the address to Gideon established human custom. Each objection receives a separate invitation to hear evidence. -/
namespace Talmud.TheGreetingOfBoazAndTheAngel
open Catalog

def words : List String := ["וכי", "תימא", "בעז", "מדעתיה", "דנפשיה", "קאמר", "ת\"ש", "(שופטים", "ו,", "יב)", "ה'", "עמך", "גבור", "החיל", "וכי", "תימא", "מלאך", "הוא", "דקאמר", "ליה", "לגדעון", "ת\"ש", "(משלי", "כג,", "כב)", "אל", "תבוז", "כי", "זקנה", "אמך"]

abbrev objections115 := words.filter (· == "תימא")

def inPassage (p : Person) : Bool :=
  if p = «boaz» then decide ((words.drop 2).take 1 = ["בעז"]) else
  if p = «gideon» then decide ((words.drop 20).take 1 = ["לגדעון"]) else
  false

theorem textualCase  :
    (inPassage «boaz» = true ∧
     inPassage «gideon» = true ∧
     (words.drop 0).take 6 = ["וכי", "תימא", "בעז", "מדעתיה", "דנפשיה", "קאמר"] ∧
     (words.drop 10).take 4 = ["ה'", "עמך", "גבור", "החיל"]) ∧
    (words[6]? = some "ת\"ש" ∧ words[7]? = some "(שופטים") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «boaz» = true ∧
     inPassage «gideon» = true ∧
     (words.drop 14).take 7 = ["וכי", "תימא", "מלאך", "הוא", "דקאמר", "ליה", "לגדעון"] ∧
     (words.drop 25).take 5 = ["אל", "תבוז", "כי", "זקנה", "אמך"]) ∧
    (objections115.length = 2 ∧ words[21]? = words[6]? ∧ words[22]? = some "(משלי") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheGreetingOfBoazAndTheAngel
