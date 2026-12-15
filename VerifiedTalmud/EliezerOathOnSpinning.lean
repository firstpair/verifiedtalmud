import VerifiedTalmud.Catalog
/-! 86b:6–7. Items are 0 the store’s dealings, 1 her spinning. Every view lets him adjure her on the store; Rabbi Eliezer adds even her spinning and her dough. The first flag marks an oath imposed initially, the second another oath to which it is added. If he means only by extension, the spinning oath needs another oath to ride on. -/
namespace Talmud.EliezerOathOnSpinning
open Catalog

def paragraph6 : List String := ["מתני׳", "המושיב", "את", "אשתו", "חנוונית", "או", "שמינה", "אפוטרופיא", "הרי", "זה", "משביעה", "כל", "זמן", "שירצה", "ר'", "אליעזר", "אומר", "אפילו", "על", "פילכה", "ועל", "עיסתה:"]
def paragraph7 : List String := ["גמ׳", "איבעיא", "להו", "ר'", "אליעזר", "על", "ידי", "גלגול", "קאמר", "או", "לכתחלה", "קאמר"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayAdjure (storekeeper eliezerView : Bool) (item : Nat) : Bool := storekeeper && (item == 0 || eliezerView)
abbrev oathOnSpinning (initially otherOath : Bool) : Bool := initially || otherOath

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 14).take 3 = ["ר'", "אליעזר", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 4 = ["אפילו", "על", "פילכה", "ועל"]) ∧
    (mayAdjure true true 1 = true ∧ mayAdjure true false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 9 = ["ר'", "אליעזר", "על", "ידי", "גלגול", "קאמר", "או", "לכתחלה", "קאמר"]) ∧
    (oathOnSpinning false true = true ∧ oathOnSpinning false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EliezerOathOnSpinning
