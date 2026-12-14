import VerifiedTalmud.Catalog
/-! 13b:3. A true flag marks a ruin in the town and a false flag a ruin in the countryside. The two locations differ in their majorities, so a ruling about one would not settle the other. This is the reasoning for needing both cases. -/
namespace Talmud.TownAndFieldRuins
open Catalog

def words : List String := ["והא", "לסתר", "או", "לחורבה", "קתני", "חדא", "לחורבה", "דמתא", "וחדא", "לחורבה", "דדברא", "וצריכי", "דאי", "אשמעינן", "חורבה", "דמתא", "בהא", "קמכשר", "רבן", "גמליאל", "משום", "דרוב", "כשרים", "אצלה", "אבל", "לחורבה", "דדברא", "דרוב", "פסולין", "אצלה", "אימא", "מודה", "ליה", "לרבי", "יהושע"]

abbrev majorityFit (town : Bool) := town

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 19).take 1 = ["גמליאל"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 34).take 1 = ["יהושע"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 14).take 10 = ["חורבה", "דמתא", "בהא", "קמכשר", "רבן", "גמליאל", "משום", "דרוב", "כשרים", "אצלה"]) ∧
    (majorityFit t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 24).take 11 = ["אבל", "לחורבה", "דדברא", "דרוב", "פסולין", "אצלה", "אימא", "מודה", "ליה", "לרבי", "יהושע"]) ∧
    (majorityFit a ≠ majorityFit b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TownAndFieldRuins
