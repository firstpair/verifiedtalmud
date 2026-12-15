import VerifiedTalmud.Catalog
/-! 130a:10–11. The flags mark that the clause “he may not make the son of the beloved the firstborn” is free for this rule and that another source is needed. Abaye derives it from that clause. Same flags. The clause is needed for Abba Ḥanan’s teaching in the name of Rabbi Eliezer (ben Hyrcanus), so it is not spare. -/
namespace Talmud.VerseNeededForAbbaHanan
open Catalog

def paragraph10 : List String := ["אמר", "ליה", "אביי", "הא", "מלא", "יוכל", "לבכר", "נפקא"]
def paragraph11 : List String := ["ההוא", "מיבעי", "ליה", "לכדתניא", "אבא", "חנן", "אמר", "משום", "רבי", "אליעזר"]

def words : List String := paragraph10 ++ paragraph11
abbrev derivedFromClause (clauseSpare otherSource : Bool) : Bool := clauseSpare && !otherSource

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «abba-hanan» then decide ((words.drop 12).take 2 = ["אבא", "חנן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 1 = ["אליעזר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «abba-hanan» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 5 = ["הא", "מלא", "יוכל", "לבכר", "נפקא"]) ∧
    (derivedFromClause true false = true ∧ derivedFromClause c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (o : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «abba-hanan» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 6 = ["ההוא", "מיבעי", "ליה", "לכדתניא", "אבא", "חנן"]) ∧
    (derivedFromClause false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.VerseNeededForAbbaHanan
