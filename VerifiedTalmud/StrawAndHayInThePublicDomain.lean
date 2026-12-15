import VerifiedTalmud.Catalog
/-! 30a:19–20. First flag: he put it in the public domain; second: someone was damaged by it. Then he pays for the damage. First flag: the thing is an obstacle; second: it lies in the public domain. Whoever takes such obstacles first acquires them, as does whoever takes the straw. רשב״ג in the mishna is taken as rabban-shimon-b-gamliel-(ii). -/
namespace Talmud.StrawAndHayInThePublicDomain
open Catalog

def paragraph19 : List String := ["מתני׳", "המוציא", "את", "תבנו", "וקשו", "לרה\"ר", "לזבלים", "והוזק", "בהן", "אחר", "חייב", "בנזקו", "וכל", "הקודם", "בהן", "זכה", "רשב\"ג", "אומר", "כל", "המקלקלין", "ברה\"ר", "והזיקו", "חייבין", "לשלם", "וכל", "הקודם", "בהן", "זכה"]
def paragraph20 : List String := ["ההופך", "את", "הגלל", "ברה\"ר", "והוזק", "בהן", "אחר", "חייב", "בנזקו:"]

def words : List String := paragraph19 ++ paragraph20
abbrev liable (inPublic causedDamage : Bool) : Bool := inPublic && causedDamage
abbrev anyoneAcquires (obstacle inPublic : Bool) : Bool := obstacle && inPublic

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 16).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (p d : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 5 = ["והוזק", "בהן", "אחר", "חייב", "בנזקו"]) ∧
    (liable true true = true ∧ liable p false = false ∧ liable false d = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 18).take 2 = ["כל", "המקלקלין"]) ∧
    (anyoneAcquires true true = true ∧ anyoneAcquires o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.StrawAndHayInThePublicDomain
