import VerifiedTalmud.Catalog
/-! 2b:30–31. Model the overlapping kinship labels in the revised case. The map records the identity of the person for each category. Assume one offering per distinct category as explained by the aligned reading of the latter clause cited by Rabbi Yitzhak. -/
namespace Talmud.ThreeProhibitionsOnePerson
open Catalog

def paragraph30 : List String := ["הני", "למה", "להו", "לחלק", "הרי", "שמות", "מוחלקין", "והרי", "גופים", "מוחלקים", "אלא", "אימא", "לחלק", "על", "אחותו", "שהיא", "אחות", "אביו", "ושהיא", "אחות", "אמו"]
def paragraph31 : List String := ["ורבי", "יצחק", "הא", "מילתא", "מנ\"ל", "נפקא", "ליה", "מן", "סיפא", "דקרא", "דכתיב", "(ויקרא", "כ,", "יז)", "ערות", "אחותו", "גלה"]

def words : List String := paragraph30 ++ paragraph31
inductive Relation where | sister | paternalAunt | maternalAunt deriving DecidableEq
abbrev counts := [Relation.sister, .paternalAunt, .maternalAunt]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 21).take 2 = ["ורבי", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 14).take 7 = ["אחותו", "שהיא", "אחות", "אביו", "ושהיא", "אחות", "אמו"]) ∧
    (counts.Nodup ∧ counts.map (fun _ => 0) = [0,0,0]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 21).take 5 = ["ורבי", "יצחק", "הא", "מילתא", "מנ\"ל"] ∧
     (words.drop 35).take 3 = ["ערות", "אחותו", "גלה"]) ∧
    (counts.length = 3 ∧ (counts.map (fun _ => 0)).eraseDups.length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeProhibitionsOnePerson
