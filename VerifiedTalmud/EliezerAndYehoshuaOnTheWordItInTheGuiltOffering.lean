import VerifiedTalmud.Catalog
/-! 10b:2–4. The flags mark that the word “it” is written and that it is written about the slaughter. Then an offering slaughtered not for its sake is unfit, as with the sin offering and the Paschal offering. Rabbi Eliezer is the Tanna Rabbi Eliezer ben Hyrcanus. The flags mark that “it” is written of the guilt offering only after the burning of its portions, and that the animal was properly slaughtered. Then even unburned portions leave it fit, so “it” cannot teach a disqualification. Rabbi Yehoshua is Rabbi Yehoshua ben Ḥananya. -/
namespace Talmud.EliezerAndYehoshuaOnTheWordItInTheGuiltOffering
open Catalog

def paragraph2 : List String := ["חזר", "רבי", "אליעזר", "ודנו", "דין", "אחר", "חטאת", "נאמר", "בה", "היא", "בשחיטה", "היא", "לשמה", "כשירה", "שלא", "לשמה", "פסולה", "ופסח", "נאמר", "בו", "הוא", "בזביחה", "הוא", "לשמו", "כשר", "שלא", "לשמו", "פסול"]
def paragraph3 : List String := ["אף", "אשם", "נאמר", "בו", "הוא", "הוא", "לשמו", "כשר", "שלא", "לשמו", "פסול"]
def paragraph4 : List String := ["אמר", "לו", "רבי", "יהושע", "חטאת", "נאמר", "בה", "היא", "בשחיטה", "היא", "לשמה", "כשרה", "שלא", "לשמה", "פסולה", "פסח", "נאמר", "בו", "הוא", "בזביחה", "הוא", "לשמו", "כשר", "שלא", "לשמו", "פסול", "אבל", "אשם", "לא", "נאמר", "בו", "הוא", "אלא", "לאחר", "הקטרת", "אימורין", "והוא", "עצמו", "שלא", "הוקטרו", "אימורין", "כשר"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev unfitNotForItsSake (itStated atSlaughter : Bool) : Bool := itStated && atSlaughter
abbrev guiltFitUnburned (itAfterBurning slaughteredProperly : Bool) : Bool := itAfterBurning && slaughteredProperly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 41).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (i s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 9).take 8 = ["היא", "בשחיטה", "היא", "לשמה", "כשירה", "שלא", "לשמה", "פסולה"]) ∧
    (unfitNotForItsSake i s = true ↔ i = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem consequence (a s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 65).take 10 = ["אבל", "אשם", "לא", "נאמר", "בו", "הוא", "אלא", "לאחר", "הקטרת", "אימורין"]) ∧
    (guiltFitUnburned a s = true ↔ a = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.EliezerAndYehoshuaOnTheWordItInTheGuiltOffering
