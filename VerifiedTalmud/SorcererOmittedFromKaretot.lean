import VerifiedTalmud.Catalog
/-! 65a:3–4. The first flag marks that the sorcerer shares one prohibition with the necromancer, the second that his sin involves an action. For Rabbi Yoḥanan the shared prohibition suffices. For Reish Lakish the sorcerer speaks with his mouth and performs no action, so he brings no sin offering. -/
namespace Talmud.SorcererOmittedFromKaretot
open Catalog

def paragraph3 : List String := ["ר'", "יוחנן", "אמר", "הואיל", "ושניהן", "בלאו", "אחד", "נאמרו"]
def paragraph4 : List String := ["ר\"ל", "אמר", "ידעוני", "לפי", "שאין", "בו", "מעשה"]

def words : List String := paragraph3 ++ paragraph4
abbrev sinOfferingForSorcerer (sameProhibition hasAction : Bool) := !sameProhibition && hasAction

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 3 = ["יוחנן", "אמר", "הואיל"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 3 = ["ר\"ל", "אמר", "ידעוני"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 5 = ["הואיל", "ושניהן", "בלאו", "אחד", "נאמרו"]) ∧
    (sinOfferingForSorcerer true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 10).take 5 = ["ידעוני", "לפי", "שאין", "בו", "מעשה"]) ∧
    (sinOfferingForSorcerer false false = false ∧ sinOfferingForSorcerer false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SorcererOmittedFromKaretot
