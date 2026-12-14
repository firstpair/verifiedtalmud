import VerifiedTalmud.Catalog
/-! 46b:3–4. The flags mark the view of Rabbi Eliezer ben Yaʼakov and a courtyard large enough to divide. A divisible courtyard is forbidden on every view. The halakha follows Rabbi Eliezer ben Yaʼakov, who permits each partner to enter a courtyard too small to divide. He is not linked because two tannaim bear the name and the passage does not say which. -/
namespace Talmud.CourtyardOfPartnersUnderVow
open Catalog

def paragraph3 : List String := ["אלא", "אמר", "רב", "יוסף", "אמר", "זעירי", "מחלוקת", "שאין", "בה", "כדי", "חלוקה", "אבל", "יש", "בה", "כדי", "חלוקה", "דברי", "הכל", "אסור"]
def paragraph4 : List String := ["אמר", "רב", "הונא", "הלכה", "כר\"א", "בן", "יעקב", "וכן", "א\"ר", "אלעזר", "הלכה", "כר'", "אליעזר", "בן", "יעקב:"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayEnter (followsEliezerBenYaakov divisible : Bool) := followsEliezerBenYaakov && !divisible

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["רב", "יוסף"]) else
  if p = «zeiri» then decide ((words.drop 5).take 1 = ["זעירי"]) else
  if p = «rav-huna» then decide ((words.drop 20).take 2 = ["רב", "הונא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 28).take 1 = ["אלעזר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 11).take 8 = ["אבל", "יש", "בה", "כדי", "חלוקה", "דברי", "הכל", "אסור"]) ∧
    (mayEnter e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 19).take 4 = ["אמר", "רב", "הונא", "הלכה"]) ∧
    (mayEnter true false = true ∧ mayEnter false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CourtyardOfPartnersUnderVow
