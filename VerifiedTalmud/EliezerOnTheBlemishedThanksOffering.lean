import VerifiedTalmud.Catalog
/-! 78b:20–21. Slaughter with intent beyond its time or outside its place consecrates the bread; if the animal is found a tereifa, the bread is not consecrated. The flags mark improper intent and a tereifa. Rabbi Eliezer says it is consecrated and the Sages say it is not. The first flag marks Rabbi Eliezer’s view, the second a blemish. -/
namespace Talmud.EliezerOnTheBlemishedThanksOffering
open Catalog

def paragraph20 : List String := ["מתני׳", "שחטה", "חוץ", "לזמנה", "וחוץ", "למקומה", "קדש", "הלחם", "שחטה", "ונמצאת", "טריפה", "לא", "קדש", "הלחם"]
def paragraph21 : List String := ["שחטה", "ונמצאת", "בעלת", "מום", "ר'", "אליעזר", "אומר", "קידש", "וחכמים", "אומרים", "לא", "קידש"]

def words : List String := paragraph20 ++ paragraph21
abbrev breadHoly (intentFlaw treifa : Bool) : Bool := !treifa
abbrev blemishHoly (eliezer blemished : Bool) : Bool := eliezer || !blemished

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 18).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 7 = ["שחטה", "חוץ", "לזמנה", "וחוץ", "למקומה", "קדש", "הלחם"]) ∧
    (breadHoly true false = true ∧ breadHoly false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 18).take 8 = ["ר'", "אליעזר", "אומר", "קידש", "וחכמים", "אומרים", "לא", "קידש"]) ∧
    (blemishHoly false true = false ∧ blemishHoly true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.EliezerOnTheBlemishedThanksOffering
