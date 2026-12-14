import VerifiedTalmud.Catalog
/-! 27a:15. The flags mark treatment of property and treatment of the person. Monetary treatment is allowed; treatment where life is at stake is not. The flags mark Rabbi Meir’s view and a public place. Rabbi Meir forbids it everywhere; the Sages permit it in public but not in private. -/
namespace Talmud.HaircutFromAGentileInPublic
open Catalog

def words : List String := ["מתני׳", "מתרפאין", "מהן", "ריפוי", "ממון", "אבל", "לא", "ריפוי", "נפשות", "ואין", "מסתפרין", "מהן", "בכל", "מקום", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "ברה\"ר", "מותר", "אבל", "לא", "בינו", "לבינו:"]

abbrev mayBeTreated (monetary personal : Bool) : Bool := monetary && !personal
abbrev haircutAllowed (meirsView publicDomain : Bool) : Bool := !meirsView && publicDomain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 3 = ["דברי", "רבי", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 8 = ["מתרפאין", "מהן", "ריפוי", "ממון", "אבל", "לא", "ריפוי", "נפשות"]) ∧
    (mayBeTreated true false = true ∧ mayBeTreated m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 21).take 3 = ["אבל", "לא", "בינו"]) ∧
    (haircutAllowed false true = true ∧ haircutAllowed true p = false ∧ haircutAllowed false false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HaircutFromAGentileInPublic
